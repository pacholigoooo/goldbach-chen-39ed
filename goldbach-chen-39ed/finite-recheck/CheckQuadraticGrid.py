"""Verify the finite grid with exact integer arithmetic and Lucas certificates."""

import json
from fractions import Fraction
from math import gcd, prod
from pathlib import Path


def check():
    data = json.loads(Path(__file__).with_name('QuadraticGrid.json').read_text())
    proven = set()
    for prime, base, factors in data['primes']:
        assert prime not in proven
        if prime == 2:
            assert base == 1 and not factors
        else:
            assert prime > 2 and 1 < base < prime
            assert len(factors) == len({r for r, _ in factors})
            assert all(r in proven and e > 0 for r, e in factors)
            assert prod(r**e for r, e in factors) == prime - 1
            assert pow(base, prime - 1, prime) == 1
            assert all(gcd(pow(base, (prime - 1) // r, prime) - 1, prime) == 1
                       for r, _ in factors)
        proven.add(prime)

    x, n = data['X'], data['n']
    assert x == 8 * 10**18 and n == 13937896637502288166
    assert x + x // 2 < n <= 2 * x and n % 1050 == 16
    grades = (0, 1, 2, 4, 8)
    grid = data['q']
    assert len(grid) == len(grades) and all(len(row) == len(grades) for row in grid)
    assert len({q for row in grid for q in row}) == len(grades)**2
    for a, row in zip(grades, grid):
        for b, q in zip(grades, row):
            assert 5 * x // 6 < q < q + 6 <= 7 * x // 8
            assert q % 4200 == 3797
            p = n - q
            assert {p, p + 2, q + 2, (q + 8) // 5, 5} <= proven
            assert 5 * ((q + 8) // 5) == q + 8
            factors = []
            for m, fixed, grade, split in (
                (q, (11, 13, 17, 19, 23, 29, 31, 41), a, lambda r: r % 4 == 1),
                (q + 6, (11, 13, 17, 19, 23, 29, 31, 41), b,
                 lambda r: r % 8 in (1, 3)),
            ):
                small = tuple(r for r in fixed if m % r == 0)
                prime_factors = (*small, m // prod(small))
                assert set(prime_factors) <= proven
                assert prod(prime_factors) == m
                assert len(set(prime_factors)) == len(prime_factors)
                count = 2**(len(prime_factors) - 1) if all(map(split, prime_factors)) else 0
                assert count == grade
                factors.extend(prime_factors)
            factors.extend([p, p + 2, q + 2, (q + 8) // 5, 5])
            assert len(set(factors)) == len(factors)

    stencil = (21, -64, 56, -14, 1)
    for k in range(4):
        assert sum(c * a**k for c, a in zip(stencil, grades)) == 0
    weights = [c * d for c in stencil for d in stencil]
    positive = sum(max(w, 0) for w in weights)
    assert positive == -sum(min(w, 0) for w in weights) == 12168
    assert Fraction(stencil[1]**2, positive) == Fraction(512, 1521)
    print(f'{len(proven)} Lucas-certified primes, all 25 simultaneous grades, '
          'all six forms square-free together, both moment stencils verified.')


if __name__ == '__main__':
    check()
