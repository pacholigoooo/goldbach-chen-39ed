"""Exact right-pool admissibility and a rational Maynard M_105 witness."""

from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import comb, factorial


POOL_LIMIT = 513_047
CENTERS = 105
TARGET_CLASS = 16
SMALL_PRIME_LIMIT = 2 * CENTERS
LOWER_RATIO = Fraction(40_059, 10_000)


def smallest_prime_factors(limit):
    factors = list(range(limit + 1))
    for prime in range(2, limit + 1):
        if factors[prime] != prime or prime * prime > limit:
            continue
        for multiple in range(prime * prime, limit + 1, prime):
            if factors[multiple] == multiple:
                factors[multiple] = prime
    return factors


def check_right_pool():
    factors = smallest_prime_factors(POOL_LIMIT + 8)

    def prime(value):
        return value >= 2 and factors[value] == value

    def two_factors(value):
        return prime(value) or prime(value // factors[value])

    pool = [
        q for q in range(5, POOL_LIMIT + 1, 6)
        if prime(q) and prime(q + 6) and two_factors(q + 2) and two_factors(q + 8)
    ]
    assert len(pool) == 1370
    residues = {2: TARGET_CLASS % 2, 3: TARGET_CLASS % 3}
    for prime_value in range(5, SMALL_PRIME_LIMIT + 1):
        if not prime(prime_value):
            continue
        removed = [0] * prime_value
        for q in pool:
            removed[q % prime_value] += 1
            removed[(q - 2) % prime_value] += 1
        if prime_value in (5, 7):
            value = TARGET_CLASS % prime_value
        else:
            value = min(range(prime_value), key=removed.__getitem__)
        residues[prime_value] = value
        pool = [
            q for q in pool
            if (value - q) % prime_value and (value - q + 2) % prime_value
        ]

    assert len(pool) == 128
    chosen = pool[:CENTERS]
    assert len(chosen) == CENTERS and chosen[-1] == 413_087
    for prime_value, value in residues.items():
        assert all((value - q) % prime_value and (value - q + 2) % prime_value
                   for q in chosen)
    print("right endpoints:", ", ".join(map(str, chosen)))
    print("target residues:", residues)


# Basis (1 - sum(t))**b * (sum(t_i**2))**c, ordered by c, then b.
BASIS_DEGREE = 19
BASIS = [(b, c) for c in range(BASIS_DEGREE // 2 + 1)
         for b in range(BASIS_DEGREE + 1 - 2 * c)]


@cache
def moment(dimension, b, c):
    """105! times the integral of a basis monomial on the simplex."""
    one_variable = [factorial(2 * j) // factorial(j) for j in range(c + 1)]
    coefficients = [1] + [0] * c
    for _ in range(dimension):
        coefficients = [
            sum(coefficients[i] * one_variable[j - i] for i in range(j + 1))
            for j in range(c + 1)
        ]
    return Fraction(
        factorial(CENTERS) * factorial(b) * factorial(c) * coefficients[c],
        factorial(dimension + b + 2 * c),
    )


def integrated_basis_term(b, c, kept_degree):
    removed_degree = 2 * (c - kept_degree)
    return Fraction(
        comb(c, kept_degree) * factorial(b) * factorial(removed_degree),
        factorial(b + removed_degree + 1),
    )


def marginal_entry(b, c, d, e):
    return CENTERS * sum(
        integrated_basis_term(b, c, i)
        * integrated_basis_term(d, e, j)
        * moment(CENTERS - 1, b + d + 2 * (c + e - i - j) + 2, i + j)
        for i in range(c + 1)
        for j in range(e + 1)
    )


def positive_vector(matrix):
    """Find a positive direction by exact congruence elimination."""
    size = len(matrix)
    basis = [[Fraction(i == j) for i in range(size)] for j in range(size)]
    for j in range(size):
        pivot = matrix[j][j]
        if pivot > 0:
            return j, basis[j]
        assert pivot < 0
        factors = [matrix[j][i] / pivot for i in range(j + 1, size)]
        for i in range(j + 1, size):
            factor = factors[i - j - 1]
            basis[i] = [x - factor * y for x, y in zip(basis[i], basis[j])]
            for t in range(i, size):
                matrix[i][t] -= factor * matrix[j][t]
                matrix[t][i] = matrix[i][t]
    raise AssertionError("no positive direction")


def quadratic_form(matrix, coefficients):
    size = len(coefficients)
    return sum(coefficients[i] * matrix[i][j] * coefficients[j]
               for i in range(size) for j in range(size))


def check_maynard_ratio():
    denominator = [
        [moment(CENTERS, b + d, c + e) for d, e in BASIS] for b, c in BASIS
    ]
    numerator = [[marginal_entry(b, c, d, e) for d, e in BASIS] for b, c in BASIS]
    difference = [
        [top - LOWER_RATIO * bottom for top, bottom in zip(top_row, bottom_row)]
        for top_row, bottom_row in zip(numerator, denominator)
    ]
    pivot, coefficients = positive_vector(difference)
    exact_ratio = (
        quadratic_form(numerator, coefficients)
        / quadratic_form(denominator, coefficients)
    )
    assert exact_ratio > LOWER_RATIO
    vector_hash = sha256(",".join(map(str, coefficients)).encode("ascii")).hexdigest()
    print("Maynard witness pivot:", pivot, "ratio:", float(exact_ratio))
    print("rational witness SHA-256:", vector_hash)

    companion_budget = Fraction(1, 1400)
    log_sieve_level = Fraction(1, 4) - Fraction(1, 10_000_000)
    coordinate_width = companion_budget / CENTERS
    divisor_moment_bound = 2 * CENTERS * Fraction(151, 100) / (
        log_sieve_level * coordinate_width
    ) + 4 * CENTERS
    assert log_sieve_level * (1 - companion_budget) * LOWER_RATIO > 1 + companion_budget
    assert divisor_moment_bound < 188_000_000
    assert Fraction(188_000_000, 2**38) < companion_budget
    short_window_moment_bound = divisor_moment_bound / 2
    assert short_window_moment_bound < 94_000_000
    assert Fraction(94_000_000, 2**37) < companion_budget


if __name__ == "__main__":
    check_right_pool()
    check_maynard_ratio()
