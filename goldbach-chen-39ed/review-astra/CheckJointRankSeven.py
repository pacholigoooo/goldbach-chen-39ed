"""Outward constants for total rank seven and both individual ranks at most four."""

from fractions import Fraction
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "normal-sol"))
from CheckChen39TrueQTripleSol import (
    EULER_UPPER, LEVEL, cells, log_interval, selberg_area_lower, vector_lower,
)
from CheckChen39CenterShapeSol import smooth_strip_mass


A = Fraction(1, 20)
B = Fraction(21, 50)
HALF_LEVEL = LEVEL / 2
SCALE = 10**12
AREA_MESH = 9000


def linear_mark_charge():
    """Upper normalized price of true marked primes in either one of the two forms."""
    total = 0
    for lo, hi in cells(A, B, 1200):
        weight = log_interval(hi / lo, 6)[1] - (hi - lo) / B
        area = selberg_area_lower(A, A, (LEVEL - hi) / 2, AREA_MESH)
        total += (SCALE * EULER_UPPER**2 * A**2 * weight / area).__ceil__()
    return Fraction(total, SCALE)


def rank_five_charge():
    """Upper price on one rank-five axis, retaining the other axis's roughness."""
    total = Fraction(0)
    step = Fraction(1, 50)
    assert 1 - 2 * B + 13 * step == B
    for index in range(13):
        lo = 1 - 2 * B + index * step
        hi = lo + step
        cap = hi + 3 * B - 1
        angle = smooth_strip_mass(cap, 1000, A, 5, 5)
        area = selberg_area_lower(HALF_LEVEL, lo, HALF_LEVEL, AREA_MESH)
        total += step * EULER_UPPER**2 * A**2 * angle / (B * area)
    return total


if __name__ == "__main__":
    threshold = 8 - 2 / B
    base, center_level = vector_lower(A, A, 2000)
    marks = 2 * linear_mark_charge()
    fifth = 2 * rank_five_charge()
    net = threshold * base - marks - fifth
    print("center sieve level", center_level)
    for label, units in (
        ("positive lower", (SCALE * threshold * base).__floor__()),
        ("two actual prime marks upper", (SCALE * marks).__ceil__()),
        ("two exact rank-five charges upper", (SCALE * fifth).__ceil__()),
        ("joint rank-seven lower", (SCALE * net).__floor__()),
    ):
        print(label, units, "/", SCALE)
    assert net > Fraction(".046704805603")
