"""Check the complete companion divisor and both signed frequency formulas."""

from cmath import exp, pi
from fractions import Fraction
from math import gcd

from CheckHeckeSquareGate import conductor_coefficient, factor, is_chen, is_prime


def ramanujan(m, coefficient):
    divisor_sum = 1
    totient = 1
    for prime, exponent in factor(m):
        magnitude = prime ** (exponent - 1)
        phi = magnitude * (prime - 1)
        if coefficient % (magnitude * prime) == 0:
            local = phi
        elif coefficient % magnitude == 0:
            local = -magnitude
        else:
            local = 0
        divisor_sum *= local
        totient *= phi
    return divisor_sum, totient


def packet(m):
    n = m + 2
    coefficient = conductor_coefficient(m)
    value, phi = ramanujan(n, coefficient)
    return Fraction(value - 1, phi - 1)


def check(limit=200000):
    actual = {}
    for m in range(5, limit + 1, 6):
        if sum(v for _, v in factor(m + 2)) > 2:
            continue
        coeff = conductor_coefficient(m)
        assert (coeff % (m + 2) == 0) == is_prime(m)
        weight = packet(m)
        if is_prime(m):
            assert weight == 1
        else:
            assert -1 <= weight <= 0
        actual[m] = (coeff, weight)
    tested = 0
    for q in actual:
        t = q + 6
        if t not in actual:
            continue
        n0, n6 = q + 2, q + 8
        combined = n0 * n6
        assert gcd(n0, n6) == 1
        delta = n6 * actual[q][0] - n0 * actual[t][0]
        truth = is_prime(q) and is_prime(t)
        assert (delta == 0) == (delta % combined == 0) == truth
        x, y = actual[q][1], actual[t][1]
        assert x * y * (x + y) / 2 <= truth
        if q <= 70:
            geometric = sum(exp(2j * pi * h * (delta % combined) / combined) for h in range(1, combined))
            expected = 1 if truth else Fraction(-1, combined - 1)
            assert abs(geometric / (combined - 1) - float(expected)) < 1e-10
        tested += 1
    for n in range(16, 10400, 1050):
        debt = Fraction(0)
        for q in range(5, n - 1, 6):
            t = q + 6
            if q not in actual or t not in actual or not is_chen(n - q):
                continue
            if not (is_prime(q) and is_prime(t)):
                debt += Fraction(1, (q + 2) * (q + 8) - 1)
        assert debt <= Fraction(13, 540)
    q, t = 2109635, 2109641
    assert conductor_coefficient(q) % 1597 == 0 and conductor_coefficient(q) % (q + 2) != 0
    assert conductor_coefficient(t) % (t + 2) == 0 and is_prime(t)
    assert (1321 + 1597 - 2)**2 - 4 * q == 254**2
    print(f'{len(actual)} actual companions and {tested} adjacent pairs checked through {limit}.')
    print('The complete-divisor test excludes the raw largest-factor counterexample; '
          '10 full targets pass the 13/540 bound.')


if __name__ == '__main__':
    check()
