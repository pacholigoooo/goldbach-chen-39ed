"""Exact local checks for Chen39GrhDivisorBand, using the physical p coordinate."""

from fractions import Fraction
from math import gcd, lcm


def prime_factors(n):
    factors = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def phi(n):
    result = n
    for prime in set(prime_factors(n)):
        result = result // prime * (prime - 1)
    return result


def check_denominators():
    checks = 0
    for d in range(1, 101):
        factors = prime_factors(d)
        if len(set(factors)) != len(factors):
            continue
        for s in range(1, 73):
            for a in {1, 2, s - 1}:
                if gcd(a, s) != 1:
                    continue
                # 1/den(a/s + j/d) = gcd(ad+js, sd)/(sd).
                numerator = sum(gcd(a * d + j * s, s * d) for j in range(d))
                assert numerator * lcm(s, d) <= 2**len(factors) * s * d**2
                checks += 1
    return checks


def residue_counts(d, r, b, wheel):
    period = lcm(d, r)
    physical_modulus = 5 * wheel * period
    counts = [0] * r
    for i in range(period):
        w = b + wheel * i
        if w % d == 0 and gcd(5 * w - 2, physical_modulus) == 1:
            counts[i % r] += 1
    return counts


def check_progressions():
    checks = 0
    wheel = 210
    for b in (17, 131, 191):
        assert gcd(b, wheel) == gcd(5 * b - 2, 5 * wheel) == 1
        for d in range(1, 241):
            factors = prime_factors(d)
            if gcd(d, 5 * wheel) != 1 or len(set(factors)) != len(factors):
                continue
            for r in range(1, 28):
                g = gcd(d, r)
                residual = d // g
                assert residue_counts(d, r, b, wheel) == residue_counts(g, r, b, wheel)
                assert phi(5 * wheel * lcm(d, r)) == phi(5 * wheel * r) * phi(residual)
                checks += 1
    return checks


def check_euler_factors():
    checks = 0
    for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        for divides_modulus in (False, True):
            previous = Fraction(1)
            for exponent in range(1, 8):
                h = Fraction(1, prime**exponent)
                if not divides_modulus:
                    h *= Fraction(-1, prime - 1)
                physical = Fraction(-1, prime - 1) if exponent == 1 and not divides_modulus else 0
                assert h - previous / prime == physical
                previous = h
                checks += 1
    return checks


if __name__ == "__main__":
    print("denominator averages:", check_denominators())
    print("physical residue rows:", check_progressions())
    print("local convolution coefficients:", check_euler_factors())
