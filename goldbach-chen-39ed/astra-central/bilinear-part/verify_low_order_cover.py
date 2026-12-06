"""Exact first-order CRT cover with real right-root probabilities."""
from fractions import Fraction as Q
from itertools import product
from math import prod

from verify_reduced_modes import primes_upto


def blocks():
    primes = primes_upto(5569)
    return [tuple(p for p in primes if 11 <= p <= 67),
            tuple(p for p in primes if 67 < p <= 5569)]


def verify():
    sets = blocks()
    theta = [prod((Q(p-5, p-4) for p in group), start=Q(1)) for group in sets]
    assert all(0 < value <= Q(1, 2) for value in theta)
    cells = {}
    for mask in product((False, True), repeat=2):
        probability = prod(val if miss else 1-val for miss, val in zip(mask, theta))
        multiplier = 1 - prod(1 if miss else -val/(1-val)
                              for miss, val in zip(mask, theta))
        assert 0 <= multiplier <= 2
        cells[mask] = probability * multiplier
    assert cells[(True, True)] == 0
    assert sum(cells.values()) == 1
    for j in range(2):
        assert sum(w for mask, w in cells.items() if mask[j]) == theta[j]
        # Conditioning on the entire block, the opposite block still integrates to 1.
    print("prime blocks", [(g[0], g[-1], len(g)) for g in sets])
    print("all-miss probabilities", [float(val) for val in theta])
    print("forbidden joint miss mass", cells[(True, True)])


if __name__ == "__main__":
    verify()
