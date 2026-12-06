"""Finite data for the 176-gap comparison and a small genuine right-hand library."""

from math import gcd, isqrt, prod


PAPER = (0, 6, 8, 14, 18, 20, 24, 30, 36, 38, 44, 50, 56, 60, 66, 74, 78,
         84, 86, 90, 98, 104, 108, 116, 120, 126, 128, 134, 140, 144, 146,
         150, 156, 164, 168, 170, 174, 176)


def factors(n):
    result = []
    d = 2
    while d <= isqrt(n):
        while n % d == 0:
            result.append(d)
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        result.append(n)
    return result


def admissible_rights(size, end):
    small = [p for p in range(2, 2 * size + 1) if factors(p) == [p]]
    wheel = prod(p for p in small if p > 7)
    rights = []
    for q in range(647, end + 1, 1050):
        if gcd(q - 2, wheel) != 1:
            continue
        if factors(q) != [q] or factors(q + 6) != [q + 6]:
            continue
        if len(factors(q + 2)) <= 2 and len(factors(q + 8)) <= 2:
            rights.append(q)
    assert (len(rights), rights[0], rights[-1]) == (size, 5897, end)
    for p in small:
        b = 16 if p <= 7 else 0
        assert all((b - q) % p and (b - q + 2) % p for q in rights)
    return rights


def main():
    points = set(PAPER)
    lengths = []
    for start in PAPER:
        if start - 6 in points:
            continue
        h = start
        while h in points:
            h += 6
        lengths.append((h - start) // 6)
    assert sum(lengths) == 38
    assert sum(k - 1 for k in lengths) == 22
    assert sum((k + 1) // 2 for k in lengths) == 23
    print("176 tuple: 22 edges, maximum independent set 23")
    rights = admissible_rights(38, 3014147)
    print("38 verified right endpoints; all 76 left shifts admissible")
    print(*rights)
    classic = admissible_rights(50, 4562897)
    print("50 verified right endpoints; all 100 left shifts admissible")
    print("classical library bounds:", classic[0], classic[-1])


if __name__ == "__main__":
    main()
