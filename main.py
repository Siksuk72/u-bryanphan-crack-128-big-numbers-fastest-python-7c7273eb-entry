"""Fastest Python factorer for up to 128 integers below 2^62.

Pipeline
--------
1. Deterministic Miller-Rabin first: primes are proved and never enter the
   stripping stage; composites usually fail the first base.
2. Batch primorial-gcd strip: one remainder tree computes
   gcd(x, product of all primes <= 100000) for every composite at once,
   splitting each x into a 100000-smooth part and a part whose prime
   factors all exceed 100000 (so a leftover below 100001^2 is prime).
3. Packed Pollard-Brent: several composite moduli are packed into one
   big integer N = product of the moduli.  Iterating y -> y^2 + c (mod N)
   advances the rho sequence modulo every packed modulus at the same
   time (CRT), and a batched gcd(q, N) reveals a factor of whichever
   component collided first.  Finished components are removed and the
   pack shrinks.  Classic Brent phases (advance r steps, then compare
   r steps against the anchor) keep half the iterations free of the
   product-accumulator update.
4. Perfect squares/cubes are peeled with isqrt / cube root before rho,
   so prime powers never reach the rho stage.

Everything is deterministic: fixed polynomial c = 1, 2, 3, ... on the
rare failure, fixed Miller-Rabin bases, no randomness, no prints.
"""

import os
from math import gcd, isqrt

# Deterministic Miller-Rabin bases for n < 2^64.
MAGIC = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
SMALL_SET = frozenset(SMALL)
PRIMORIAL_47 = 614889782588491410
# Product of all primes <= 316: a composite <= 100000 always shares a
# factor with it, so gcd(m, PRIMORIAL_316) == 1 proves m prime there.
PRIMORIAL_316 = (
    61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210
)
STRIP_BOUND = 100000
PACK_BITS = 440
RHO_BATCH = 128


def _mr(m, bases):
    d = m - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in bases:
        a %= m
        if a == 0:
            continue
        x = pow(a, d, m)
        if x == 1 or x == m - 1:
            continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True


def is_prime(m):
    if m < 50:
        return m in SMALL_SET
    if gcd(m, PRIMORIAL_47) > 1:
        return False
    if m < 4294967296:  # bases 2, 7, 61 decide n < 2^32
        return _mr(m, (2, 7, 61))
    if m < 1152302898747:  # bases 2, 3, 5, 7, 11 decide n below this
        return _mr(m, (2, 3, 5, 7, 11))
    return _mr(m, MAGIC)


def seq_rho(m):
    """One proper factor of composite m, classic Pollard-Brent."""
    if m % 2 == 0:
        return 2
    c = 1
    while True:
        y = 2
        r = 1
        g = 1
        while g == 1 and r <= 1 << 24:
            x = y
            for _ in range(r):
                y = (y * y + c) % m
            k = 0
            while k < r and g == 1:
                ys = y
                q = 1
                seg = RHO_BATCH if RHO_BATCH < r - k else r - k
                for _ in range(seg):
                    y = (y * y + c) % m
                    q = q * (x - y) % m
                g = gcd(q, m)
                k += seg
            r <<= 1
        if g == m:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % m
                g = gcd(x - ys, m)
        if 1 < g < m:
            return g
        c += 1  # unlucky polynomial for this m; retry deterministically


def packed_rho(ms):
    """One proper factor of each composite in ms, packed via CRT."""
    k = len(ms)
    if k == 1:
        return [seq_rho(ms[0])]
    factors = [None] * k
    remaining = list(range(k))
    n_pack = 1
    for i in remaining:
        n_pack *= ms[i]
    c = 1
    y = 2
    r = 1
    while remaining and r <= 1 << 23:
        x = y
        for _ in range(r):
            y = (y * y + c) % n_pack
        steps = 0
        while steps < r and remaining:
            seg = RHO_BATCH if RHO_BATCH < r - steps else r - steps
            ys = y
            q = 1
            for _ in range(seg):
                y = (y * y + c) % n_pack
                q = q * (x - y) % n_pack
            steps += seg
            g = gcd(q, n_pack)
            if g == 1:
                continue
            still = []
            for i in remaining:
                m = ms[i]
                gi = gcd(g, m)
                if gi == 1:
                    still.append(i)
                elif gi < m:
                    factors[i] = gi
                else:
                    # The whole modulus divided the batch product:
                    # replay this segment modulo m alone to isolate
                    # the step (and factor) responsible.
                    xi = x % m
                    yi = ys % m
                    found = None
                    for _ in range(seg):
                        yi = (yi * yi + c) % m
                        gg = gcd(xi - yi, m)
                        if gg > 1:
                            found = gg
                            break
                    factors[i] = found if found is not None and found < m else -1
            remaining = still
            if remaining:
                n_pack = 1
                for i in remaining:
                    n_pack *= ms[i]
                y %= n_pack
                x %= n_pack
        r <<= 1
    for i in range(k):
        if factors[i] is None or factors[i] == -1:
            factors[i] = seq_rho(ms[i])
    return factors


def _primorial():
    """Product of all primes <= STRIP_BOUND, from primorial.txt if present."""
    try:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "primorial.txt")
        with open(path, "rb") as fh:
            data = fh.read()
        if len(data) == 35955:
            return int(data, 16)
    except OSError:
        pass
    # Fallback (slower, still correct): sieve + product tree.
    bound = STRIP_BOUND
    sieve = bytearray(b"\x01") * (bound + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(bound ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:bound + 1:i] = b"\x00" * (((bound - i * i) // i) + 1)
    vals = [i for i in range(2, bound + 1) if sieve[i]]
    while len(vals) > 1:
        vals = [vals[i] * vals[i + 1] for i in range(0, len(vals) - 1, 2)] + (
            [vals[-1]] if len(vals) % 2 else []
        )
    return vals[0]


def batch_strip(ms, primorial):
    """Split each m into (smooth, rest): smooth holds every prime factor
    <= STRIP_BOUND with full multiplicity; rest has none."""
    if not ms:
        return []
    levels = [list(ms)]
    while len(levels[-1]) > 1:
        cur = levels[-1]
        levels.append(
            [cur[i] * cur[i + 1] for i in range(0, len(cur) - 1, 2)]
            + ([cur[-1]] if len(cur) % 2 else [])
        )
    rems = [primorial % levels[-1][0]]
    for lvl in range(len(levels) - 1, 0, -1):
        cur = levels[lvl - 1]
        rems = [rems[i // 2] % node for i, node in enumerate(cur)]
    out = []
    for m, rem in zip(ms, rems):
        g = gcd(m, rem)
        if g == 1:
            out.append((1, m))
            continue
        rest = m // g
        # Repeated gcd against g peels prime powers of the small primes.
        gg = gcd(rest, g)
        while gg > 1:
            rest //= gg
            gg = gcd(rest, g)
        out.append((m // rest, rest))
    return out


def solve(numbers):
    uniq = list(dict.fromkeys(numbers))
    results = {u: [] for u in uniq}
    prime_cache = {}

    def prime(m):
        v = prime_cache.get(m)
        if v is None:
            v = is_prime(m)
            prime_cache[m] = v
        return v

    # Miller-Rabin first; only composites go through the batch strip.
    to_strip = []
    for u in uniq:
        if prime(u):
            results[u].append(u)
        else:
            to_strip.append(u)
    pieces = []  # (original, value, kind) kind: 1 smooth, 2 rest, 0 general
    if to_strip:
        for u, (smooth, rest) in zip(to_strip, batch_strip(to_strip, _primorial())):
            if smooth > 1:
                pieces.append((u, smooth, 1))
            if rest > 1:
                pieces.append((u, rest, 2))

    rest_prime_limit = (STRIP_BOUND + 1) * (STRIP_BOUND + 1)
    while pieces:
        next_pieces = []
        rho_pool = []
        for orig, m, kind in pieces:
            if m == 1:
                continue
            if kind == 2 and m < rest_prime_limit:
                results[orig].append(m)
                continue
            if kind == 1:
                if m <= STRIP_BOUND and gcd(m, PRIMORIAL_316) == 1:
                    results[orig].append(m)
                    continue
                if gcd(m, PRIMORIAL_47) > 1:
                    for p in SMALL:
                        while m % p == 0:
                            results[orig].append(p)
                            m //= p
                    if m == 1:
                        continue
            if prime(m):
                results[orig].append(m)
                continue
            sq = isqrt(m)
            if sq * sq == m:
                next_pieces.append((orig, sq, 0))
                next_pieces.append((orig, sq, 0))
                continue
            cb = round(m ** (1 / 3))
            cubed = False
            for cand in (cb - 1, cb, cb + 1):
                if cand > 1 and cand * cand * cand == m:
                    next_pieces += [(orig, cand, 0)] * 3
                    cubed = True
                    break
            if cubed:
                continue
            rho_pool.append((orig, m))
        if rho_pool:
            # Largest first, packed by total bit length so each pack's
            # CRT modulus stays near PACK_BITS bits.
            rho_pool.sort(key=lambda t: -t[1])
            packs = []
            cur = []
            cur_bits = 0
            for item in rho_pool:
                bits = item[1].bit_length()
                if cur and (cur_bits + bits > PACK_BITS or len(cur) >= 12):
                    packs.append(cur)
                    cur = []
                    cur_bits = 0
                cur.append(item)
                cur_bits += bits
            if cur:
                packs.append(cur)
            for chunk in packs:
                ms = [m for _, m in chunk]
                facs = [None] * len(ms)
                odd = []
                for j, m in enumerate(ms):
                    if m % 2 == 0:
                        facs[j] = 2
                    else:
                        odd.append(j)
                if odd:
                    sub = packed_rho([ms[j] for j in odd])
                    for j, f in zip(odd, sub):
                        facs[j] = f
                for (orig, m), f in zip(chunk, facs):
                    next_pieces.append((orig, f, 0))
                    next_pieces.append((orig, m // f, 0))
        pieces = next_pieces

    return [" ".join(map(str, sorted(results[n]))) for n in numbers]


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    names = [n for n in os.listdir(in_dir) if n.endswith(".in")]
    name = sorted(names)[0] if names else os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as fh:
        data = list(map(int, fh.read().split()))
    numbers = data[1:1 + data[0]] if data else []
    lines = solve(numbers)
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "wb") as fh:
        fh.write(("\n".join(lines) + "\n").encode())


if __name__ == "__main__":
    main()
