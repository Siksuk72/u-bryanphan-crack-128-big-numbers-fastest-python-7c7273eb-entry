"""Regenerate primorial.txt: the product of all primes <= 100000,
written as one line of hex (35954 digits).  Run once; the entry only
reads it.  main.py also rebuilds the same value itself if the file is
missing.
"""

BOUND = 100000


def main():
    sieve = bytearray(b"\x01") * (BOUND + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(BOUND ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:BOUND + 1:i] = b"\x00" * (((BOUND - i * i) // i) + 1)
    vals = [i for i in range(2, BOUND + 1) if sieve[i]]
    while len(vals) > 1:
        vals = [vals[i] * vals[i + 1] for i in range(0, len(vals) - 1, 2)] + (
            [vals[-1]] if len(vals) % 2 else []
        )
    text = format(vals[0], "x") + "\n"
    with open("primorial.txt", "w") as fh:
        fh.write(text)
    print(len(text), "bytes")


if __name__ == "__main__":
    main()
