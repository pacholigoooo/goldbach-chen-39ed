"""Test the level-256 CM form by direct counts on its elliptic curve."""

from functools import cache
from math import gcd, isqrt, prod

from CheckChen39FixedSixTheta import factors, smallest_factors


@cache
def trace(p):
    squares = {x * x % p for x in range(1, (p + 1) // 2)}
    result = 0
    for x in range(p):
        value = (x * (x * (x + 1) - 3) + 1) % p
        if value:
            result += -1 if value in squares else 1
    return result


def coefficient(prime_factors, radical=False):
    result = 1
    for p in set(prime_factors):
        exponent = 1 if radical else prime_factors.count(p)
        previous, current = 1, trace(p)
        for _ in range(1, exponent):
            previous, current = current, trace(p) * current - p * previous
        result *= current
    return result


def norm_pairs(m):
    for y in range(1, isqrt(m // 2) + 1):
        x = isqrt(m - 2 * y * y)
        if x * x + 2 * y * y == m and x > 0:
            yield x, y


def main():
    limit = 20_000
    least = smallest_factors(limit + 6)
    squarefree_count = prime_count = primitive_count = matrix_count = 0
    power_examples = []
    for q in range(11, limit + 1, 24):
        t = q + 6
        assert gcd(q, t) == 1
        left, right = factors(q, least), factors(t, least)
        original = len(left) == len(right) == 1
        powers = len(set(left)) == len(set(right)) == 1
        signed = coefficient(left) * coefficient(right)
        reduced = coefficient(left + right, radical=True)
        assert reduced % 8 in (0, 4)
        assert (reduced % 8 == 4) == powers
        if powers and not original:
            power_examples.append((q, t, prod(set(left)), prod(set(right))))
        squarefree = len(left) == len(set(left)) and len(right) == len(set(right))
        if squarefree:
            squarefree_count += 1
            assert signed % 8 in (0, 4)
            assert (signed % 8 == 4) == original
            prime_count += original
        pair_count = 0
        for x, y in norm_pairs(q):
            for z, w in norm_pairs(t):
                a, b, c, d = (z - x) // 2, y - w, w + y, z + x
                assert a * d - b * c == 3
                assert (d // 2 - a, (b + c) // 2, d // 2 + a, (c - b) // 2) == (x, y, z, w)
                pair_count += 1
        if squarefree:
            assert bool(pair_count % 2) == original
            primitive_count += bool(pair_count)
        matrix_count += pair_count
    assert (trace(3), trace(11), trace(17), trace(19)) == (-2, -6, -6, -2)
    assert trace(5) == 0
    print("Squarefree pairs:", squarefree_count, "prime pairs:", prime_count)
    print("Squarefree pairs represented on both sides:", primitive_count)
    print("Positive norm-pair matrices, including nonsquarefree:", matrix_count)
    print("Odd prime-power exceptions for the radical test:", power_examples[:6],
          "total:", len(power_examples))


if __name__ == "__main__":
    main()
