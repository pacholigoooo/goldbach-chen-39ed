"""Check Hurwitz conductor identities and the discrete double-prime detector."""

from fractions import Fraction
from functools import cache
from math import comb, factorial, isqrt, prod


@cache
def factor(m):
    factors = []
    candidate = 2
    while candidate * candidate <= m:
        exponent = 0
        while m % candidate == 0:
            exponent += 1
            m //= candidate
        if exponent:
            factors.append((candidate, exponent))
        candidate += 1
    if m > 1:
        factors.append((m, 1))
    return tuple(factors)


@cache
def is_prime(m):
    return m > 1 and factor(m) == ((m, 1),)


def is_chen(m):
    return is_prime(m) and sum(e for _, e in factor(m + 2)) <= 2


@cache
def hurwitz(discriminant):
    """Count reduced positive forms, including imprimitive forms and stabilizers."""
    weight_six = 0
    for a in range(1, isqrt(discriminant // 3) + 1):
        for b in range(-a, a + 1):
            numerator = b * b + discriminant
            if numerator % (4 * a):
                continue
            c = numerator // (4 * a)
            if a > c or b < 0 and (abs(b) == a or a == c):
                continue
            if a == c and b == 0:
                weight_six += 3
            elif a == b == c:
                weight_six += 2
            else:
                weight_six += 6
    return Fraction(weight_six, 6)


@cache
def conductor_coefficient(m):
    local = []
    for ell, exponent in factor(m):
        power = ell**exponent
        local.append(power if ell % 3 == 1 else power + 2 * ((power - 1) // (ell - 1)))
    return prod(local)


@cache
def gate(m):
    assert m % 6 == 5
    difference = conductor_coefficient(m) - m
    assert difference % 2 == 0 and (difference // 2) % 6 == 1
    return Fraction(2, difference)


@cache
def split_corrected_gate(m):
    divisors = [(1, 1)]
    for ell, _ in factor(m):
        if ell % 3 == 1:
            divisors += [(ell * d, -sign) for d, sign in divisors]
    return sum(Fraction(sign, d) * gate(m // d) for d, sign in divisors)


def interpolant(v, degree):
    return prod(((6 * j + 1) * v - 1) / (6 * j) for j in range(1, degree + 1))


def check_hurwitz():
    tested = 0
    for m in range(5, 216, 6):
        assert conductor_coefficient(m) == 3 * hurwitz(3 * m * m)
        tested += 1
    pair_count = 0
    for m in range(5, 90, 6):
        kappa = 3 if m % 4 == 1 else 1
        argument = kappa * m
        for ell in (5, 7, 11, 13, 17):
            character = pow((-argument) % ell, (ell - 1) // 2, ell)
            if character == ell - 1:
                character = -1
            correction = ell * hurwitz(argument // ell**2) if argument % ell**2 == 0 else 0
            assert hurwitz(ell**2 * argument) + correction == (ell + 1 - character) * hurwitz(argument)
            pair_count += 1
    return tested, pair_count


def check_lattice(limit):
    for m in range(5, limit + 1, 6):
        value = gate(m)
        assert value.numerator == 1 and (value == 1) == is_prime(m)
        corrected = split_corrected_gate(m)
        has_split = any(ell % 3 == 1 for ell, _ in factor(m))
        assert corrected == (0 if has_split else value)
        if not is_prime(m):
            assert corrected**3 * m**2 <= 1
        pair = value * gate(m + 6)
        rank = (pair.denominator - 1) // 6
        for degree in range(7):
            fitted = interpolant(pair, degree)
            if not rank:
                assert fitted == 1
                continue
            expected = Fraction((-1)**degree * comb(rank - 1, degree), pair.denominator**degree)
            assert fitted == expected and abs(fitted) * 6**degree * factorial(degree) <= 1


def check_targets(targets):
    max_error = Fraction(0)
    rows = []
    for n in targets:
        true_count = 0
        second_moment = Fraction(0)
        minorant = Fraction(0)
        majorant = Fraction(0)
        contributors = 0
        for q in range(5, n - 1, 6):
            t = q + 6
            if not is_chen(n - q) or any(sum(e for _, e in factor(m)) > 2 for m in (q + 2, t + 2)):
                continue
            contributors += 1
            true_count += is_prime(q) and is_prime(t)
            scalar = gate(q) * gate(t)
            second_moment += (split_corrected_gate(q) * split_corrected_gate(t))**2
            minorant += scalar * interpolant(scalar, 3)
            majorant += scalar * interpolant(scalar, 2)
        error = second_moment - true_count
        assert 0 <= error < Fraction(11, 100) and int(second_moment) == true_count
        assert minorant <= true_count <= majorant
        rows.append((n, contributors, true_count))
        max_error = max(error, max_error)
    return rows, max_error


if __name__ == '__main__':
    count, probes = check_hurwitz()
    print(f'{count} conductor coefficients checked by reduced forms; {probes} prime-square Hecke probes checked.')
    check_lattice(12000)
    print('All 2000 endpoints through 11999 checked, with degrees 0 through 6 at their successive pairs.')
    rows, error = check_targets(range(16, 10400, 1050))
    print('Targets (n, actual same-companion stock, genuine right pairs):', rows)
    print(f'Maximum excess of split-corrected second moment in these targets: {float(error):.10g}')
