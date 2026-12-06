"""Verify the CRT partition counts and the frequency filter on small factorizations."""

from cmath import exp
from collections import Counter
from itertools import combinations, product
from math import pi, prod


def stirling(row_size, groups):
    values = [1] + [0] * groups
    for _ in range(row_size):
        values = [0] + [j * values[j] + values[j - 1] for j in range(1, groups + 1)]
    return values[groups]


def roots(factors):
    modulus = prod(factors)
    ids = [(modulus // p) * pow(modulus // p, -1, p) for p in factors]
    all_roots = [sum(a * b for a, b in zip(signs, ids)) % modulus
                 for signs in product((1, -1), repeat=len(ids))]
    assert len(set(all_roots)) == 2 ** len(factors)
    return modulus, [x for x in all_roots if x not in (1, modulus - 1)]


def linear_quadratic_coefficients(j):
    coefficients = [1, 0, 0]
    for i in range(j):
        p, q, r = coefficients
        coefficients = [-i * p, p - i * q, q - i * r]
    return coefficients[1], coefficients[2]


def unit(x, m):
    return exp(2j * pi * (x % m) / m)


def mean_phase(x, m, length, first):
    return sum(unit((h + first) * x, m) for h in range(length)) / length


def main():
    collections = [(13,), (13, 17), (13, 17, 19), (13**2, 17, 19, 23),
                   (13, 17, 19, 23, 29)]
    tested = tuples = 0
    for factors in collections:
        r = len(factors)
        m, nontrivial = roots(factors)
        a, b = 1, 1
        for j in range(2, 6):
            if j > len(nontrivial):
                count = 0
            else:
                sums = Counter(sum(xs) % m for xs in combinations(nontrivial, j))
                count = sums[j - 2]
                tuples += sum(sums.values())
                for v in sums:
                    assert prod(v - (j - 2 * h) for h in range(j + 1)) % m == 0
            assert count == stirling(r, j)
            linear, quadratic = linear_quadratic_coefficients(j)
            a += linear * count
            b += (linear + quadratic) * count
            tested += 1
        assert a == int(r == 1) and b == int(r <= 2)
    m, _ = roots((13, 17, 19, 23))
    bands, width = 11, 7
    inv = pow(bands, -1, m)
    for v in range(-57, 58):
        lhs = mean_phase(inv * v, m, bands * width, 1) ** 2
        rhs = (mean_phase(inv * v, m, bands, 1) * mean_phase(v, m, width, 0)) ** 2
        assert abs(lhs - rhs) < 1e-12
        if 0 < abs(v) < bands:
            assert abs(lhs) < (35 / m) ** 2
    print(f"PASS: {tested} partition/rank identities, {tuples} distinct-root subsets,"
          f" {2 * 57 + 1} band-factorization checks.")


if __name__ == "__main__":
    main()
