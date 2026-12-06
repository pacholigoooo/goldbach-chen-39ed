"""Verify equal-moment unweighted subsets at one target, without third-party code."""

import json
from collections import Counter
from functools import cache
from itertools import accumulate
from math import prod
from pathlib import Path


BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
FIRST_COMPOSITE = 318665857834031151167461
GRADE = (0, 1, 2, 4, 8)


@cache
def is_prime(value):
    """Sorenson and Webster, Theorem 1.1, applies below FIRST_COMPOSITE."""
    assert 1 < value < FIRST_COMPOSITE
    if value in BASES:
        return True
    if any(value % p == 0 for p in BASES):
        return False
    odd = value - 1
    twos = 0
    while not odd % 2:
        twos += 1
        odd //= 2
    for p in BASES:
        x = pow(p, odd, value)
        if x in (1, value - 1):
            continue
        for _ in range(twos - 1):
            x = x * x % value
            if x == value - 1:
                break
        else:
            return False
    return True


def center(value, classes):
    # All large cofactors in this certificate were claimed prime. Check this.
    small = [p for p in (11, 13, 17, 19, 23, 29, 31, 41) if value % p == 0]
    factors = (*small, value // prod(small))
    assert len(set(factors)) == len(factors) and all(map(is_prime, factors))
    assert prod(factors) == value
    count = 2**(len(factors) - 1) if all(p % 8 in classes for p in factors) else 0
    return count, factors


def check():
    path = Path(__file__).with_name('UnweightedQuadraticGrid.json')
    data = json.loads(path.read_text())
    x, n = data['X'], data['n']
    assert x == 8 * 10**18 and n == 13937896637502288166
    assert x + x // 2 < n <= 2 * x and n % 1050 == 16
    assert data['wheel'] == 4200
    grid = data['q']
    stencil = (21, -64, 56, -14, 1)
    counts = [Counter(), Counter()]
    seen = set()
    assert len(grid) == 5 and all(len(row) == 5 for row in grid)
    for i, row in enumerate(grid):
        for j, cell in enumerate(row):
            difference = stencil[i] * stencil[j]
            assert len(cell) == abs(difference) and all(g > 0 for g in cell)
            q_values = accumulate((g * 4200 for g in cell[1:]), initial=cell[0])
            for q in q_values:
                assert q not in seen and q % 4200 == 3797
                seen.add(q)
                assert 5 * x // 6 < q < q + 6 <= 7 * x // 8
                a, first = center(q, {1, 5})
                b, second = center(q + 6, {1, 3})
                assert (a, b) == (GRADE[i], GRADE[j])
                p = n - q
                assert (q + 8) % 5 == 0
                edges = (p, p + 2, q + 2, (q + 8) // 5, 5)
                assert all(map(is_prime, edges))
                all_factors = (*first, *second, *edges)
                assert len(set(all_factors)) == len(all_factors)
                counts[difference < 0][a, b] += 1
    assert len(seen) == 24336
    plus, minus = counts
    assert sum(plus.values()) == sum(minus.values()) == 12168
    assert (plus[1, 1], minus[1, 1]) == (4096, 0)
    for degree in range(4):
        for x0 in GRADE:
            for axis in (0, 1):
                sums = [sum(m * pair[axis]**degree for pair, m in spectrum.items()
                            if pair[1 - axis] == x0) for spectrum in counts]
                assert sums[0] == sums[1]
    print(f'{len(seen)} distinct points; subset sizes 12168, 12168; genuine counts '
          f'4096, 0; all 40 conditional moment sums equal; '
          f'{is_prime.cache_info().currsize} certified distinct prime inputs.')


if __name__ == '__main__':
    check()
