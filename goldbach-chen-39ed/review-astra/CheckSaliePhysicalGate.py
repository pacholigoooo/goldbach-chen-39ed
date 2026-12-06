"""Exact root traces and two central-window candidates on the same wheel."""

from collections import Counter
from fractions import Fraction
from math import gcd, prod


def factor(number):
    factors = {}
    prime = 2
    while prime * prime <= number:
        while number % prime == 0:
            factors[prime] = factors.get(prime, 0) + 1
            number //= prime
        prime += 1 if prime == 2 else 2
    if number > 1:
        factors[number] = factors.get(number, 0) + 1
    return factors


def ramanujan(exponent, factors):
    value = 1
    for prime, power in factors.items():
        modulus = prime**power
        if exponent % modulus == 0:
            value *= (prime - 1) * prime ** (power - 1)
        elif exponent % (modulus // prime) == 0:
            value *= -(prime ** (power - 1))
        else:
            return 0
    return value


def check_trace(modulus):
    factors = factor(modulus)
    roots = [x for x in range(2, modulus - 1) if x * x % modulus == 1]
    coefficients = Counter((x - y) % modulus for x in roots for y in roots)
    coefficients.subtract((2 * x) % modulus for x in roots)
    trace = sum(count * ramanujan(k, factors) for k, count in coefficients.items())
    phi = ramanujan(0, factors)
    local = [
        Fraction(-1, prime - 1) if power == 1 else Fraction(0)
        for prime, power in factors.items()
    ]
    rank = len(factors)
    expected = 2 + (2**rank - 4) * (prod(1 + a for a in local) - prod(local))
    assert Fraction(trace, phi) == expected
    assert len(roots) == 2**rank - 2
    if rank <= 2:
        expected_constant = 0 if rank == 1 else 2
        assert coefficients[0] == expected_constant
        assert all(k == 0 or value == 0 for k, value in coefficients.items())
    else:
        assert trace > 2 * phi
    return rank


def check_physical_pair():
    scale = 10_000_000
    target = 15_001_216
    assert 3 * scale < 2 * target <= 4 * scale
    assert target % 30 == 16
    rows = [
        (8_443_397, 1_117, 7_559, 1_753_689, (2_531, 2_591), (73, 115_663)),
        (8_570_447, 863, 9_931, 3_952_539, (101, 63_671), (8_570_449,)),
    ]
    for index, (q, r, s, x, left_factors, free_factors) in enumerate(rows):
        assert 6 * q > 5 * scale and 8 * q <= 7 * scale
        assert q % 1050 == 347
        p, t, u, v = target - q, q + 6, (q + 8) // 5, q + 2
        assert gcd(p * (p + 2), 1050) == 1 and 5 * u == q + 8
        assert all(factor(prime) == {prime: 1} for prime in (p, q, u, r, s))
        assert factor(p + 2) == dict.fromkeys(left_factors, 1)
        assert factor(v) == dict.fromkeys(free_factors, 1)
        assert min(*left_factors, *free_factors) ** 5 > scale
        assert t == r * s and r < s and r**3 > scale
        assert 1 < x < t - 1 and x * x % t == 1
        if index == 0:
            assert t < 8 * x < 3 * t
        else:
            assert 3 * t < 8 * x < 4 * t
    q = 8_486_447
    p, t, u, v = target - q, q + 6, (q + 8) // 5, q + 2
    assert 6 * q > 5 * scale and 8 * q <= 7 * scale and q % 1050 == 347
    assert 5 * u == q + 8 and gcd(p * (p + 2), 1050) == 1
    assert all(factor(prime) == {prime: 1} for prime in (p, q, t, u))
    assert factor(p + 2) == {677: 1, 9623: 1}
    assert factor(v) == {277: 1, 30637: 1}
    assert 277**5 > scale
    print("same target", target, "same right row", q % 1050, "complete witness", q)


if __name__ == "__main__":
    rank_counts = Counter(check_trace(m) for m in range(3, 2001, 2))
    print("checked odd moduli by distinct-prime rank", sorted(rank_counts.items()))
    check_physical_pair()
