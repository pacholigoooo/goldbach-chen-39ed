"""Certified joint ranks (at most 4, at most 4, total at most 7) and outer rank 13."""

from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys

import numpy as np

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "normal-sol"))
import CheckChen39TrueQTripleSol as sieve
from CheckChen39CenterShapeSol import smooth_strip_mass


A, B, OUTER = Q(".051"), Q(".411"), Q(".002")
R = sieve.LEVEL / 2
MESH, UNIT, SMALL_UNIT, SMALL_MESH = 27000, 10**5, 10**6, 500
PARTS, ROUND = 48, 10**12


def round_upper(value):
    return Q((ROUND * value).__ceil__(), ROUND)


def high_density(cutoff, edges, rho):
    """Lower Dickman density at the right edge of each physical cell."""
    top = sieve.RHO_MESH * edges * cutoff.denominator
    bottom = MESH * cutoff.numerator
    indices = (top + bottom - 1) // bottom
    return np.array([int(rho[k]) * UNIT // sieve.OUTPUT_SCALE if k < len(rho) else 0
                     for k in indices], dtype=np.int64)


@cache
def small_axis_weights():
    # Integrate in the variable z / OUTER. Assign each full cell to its upper physical edge.
    rho, _ = sieve.dickman_lower()
    sums = [0] * ((10 * MESH * OUTER).__ceil__() + 1)
    for j in range(1, 10 * SMALL_MESH + 1):
        physical = (MESH * OUTER * j / SMALL_MESH).__ceil__()
        index = (sieve.RHO_MESH * j + SMALL_MESH - 1) // SMALL_MESH
        if index < len(rho):
            sums[physical] += int(rho[index])
    return np.array([w * SMALL_UNIT // (sieve.OUTPUT_SCALE * SMALL_MESH) for w in sums],
                    dtype=np.int64)


@cache
def area_table(first, second):
    rho, _ = sieve.dickman_lower()
    count = int(R * MESH) + 2
    edges = np.arange(1, count + 1, dtype=np.int64)
    assert count * UNIT**2 < 2**63 and count**2 * UNIT < 2**63
    mass = np.convolve(high_density(first, edges, rho), high_density(second, edges, rho))
    pair_area = np.zeros(count, dtype=np.int64)
    pair_area[2:] = np.cumsum(mass[:count - 2] // UNIT)
    small = small_axis_weights()
    assert int(pair_area[-1]) * int(small.sum()) < 2**63
    return np.convolve(pair_area, small)[:count]


def mixed_area(first, second, radius):
    first, second = sorted((first, second))
    table = area_table(first, second)
    mass = int(table[(radius * MESH).__floor__()])
    return OUTER * Q(mass, UNIT * SMALL_UNIT * MESH**2)


def selected_prime_charge(euler):
    total = Q(0)
    for lo, hi in sieve.cells(A, B, 4500):
        weight = sieve.log_interval(hi / lo, 6)[1] - (hi - lo) / B
        rate = 1 / mixed_area(A, A, (sieve.LEVEL - hi) / 2)
        if lo > Q(".36"):
            # The marked prime is distinguished, so the remaining rough product is unordered.
            angle = sieve.buchstab_tail_upper(A / (1 - lo), 1, 600) / (1 - hi)
            rate = min(rate, angle / mixed_area(R, A, R))
        total += round_upper(euler * weight * rate)
    return total


def exact_fifth_charge(euler):
    total = Q(0)
    step = (3 * B - 1) / PARTS
    for j in range(PARTS):
        lo = 1 - 2 * B + j * step
        cap = Q((4000 * (lo + step + 3 * B - 1)).__ceil__(), 4000)
        mass = smooth_strip_mass(cap, 4000, A, 5, 5)
        total += round_upper(step * euler * mass / (B * mixed_area(R, lo, R)))
    return total


def outer_bad_charge(euler, threshold):
    rate = (threshold - 2 + 2 * A / B) / sieve.triple_area_lower(R, A, A, R, MESH)
    step = (B - A) / PARTS
    for j in range(PARTS):
        lo = A + j * step
        rate += 2 * step / (B * sieve.triple_area_lower(R, A, lo, R, MESH))
    return euler * rate * sieve.buchstab_tail_upper(OUTER, 14, 600)


if __name__ == "__main__":
    threshold = 8 - 2 / B
    euler = sieve.EULER_UPPER**3 * A**2 * OUTER
    positive, levels = sieve.triple_vector_lower(A, A, OUTER, 2000)
    paid = (2 * selected_prime_charge(euler), 2 * exact_fifth_charge(euler),
            outer_bad_charge(euler, threshold))
    net = threshold * positive - sum(paid)
    print("center and outer sieve levels", *levels)
    print("positive lower", (ROUND * threshold * positive).__floor__(), "/", ROUND)
    for name, value in zip(("two real marks", "two fifth-rank fees", "outer bad rank"), paid):
        print(name, (ROUND * value).__ceil__(), "/", ROUND)
    print("net lower", (ROUND * net).__floor__(), "/", ROUND)
    assert net > Q(".00335")
