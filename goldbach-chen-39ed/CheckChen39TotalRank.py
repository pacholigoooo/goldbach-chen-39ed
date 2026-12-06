"""Directed certificate for the single prime mark in the total-rank estimate."""

from fractions import Fraction as Q
from pathlib import Path
import sys


weights = Path(__file__).resolve().parent / "astra-central" / "marked-loss-1203" / "weight"
sys.path.insert(0, str(weights))
from CheckFranzeResidualBase import (
    DENSITY_SCALE, certified_coefficient, cube_prefix, dickman_enclosure,
)
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI


def marked_upper(a, b, level, mesh=900, step=Q(1, 4000)):
    """Integrate an upper sum divided by a lower bound on the Selberg mass."""
    count = ((level - a) * mesh / (2 * a)).__floor__() + 1
    density_lo, _ = dickman_enclosure(mesh, count + 1)
    cells = density_lo[1:]
    width = ((sum(cells) ** 3).bit_length() + 8) // 8
    prefix = [0]
    for mass in cube_prefix(cells, width, count):
        prefix.append(prefix[-1] + mass)

    inverse_units = TIGHT_EULER_HI**3 * (DENSITY_SCALE * mesh) ** 3
    scale = 10**12
    upper = 0
    left = a
    while left < b:
        right = min(left + step, b)
        cutoff = ((level - right) * mesh / (2 * a)).__floor__()
        cdf_mass = prefix[cutoff - 2]
        assert cutoff >= 3 and cdf_mass > 0
        area = (right - left) * (1 / left - 1 / b)
        upper += (scale * 3 * area * inverse_units / cdf_mass).__ceil__()
        left = right
    return Q(upper, scale)


def main():
    a, b = Q(".035"), Q(".41")
    lower = certified_coefficient(Q(".4998"), a, 900)
    upper = marked_upper(a, b, Q(".4993"))
    threshold = Q(11, 2)
    net = lower - upper / threshold
    assert net > 0
    assert threshold + 1 / b < 8
    assert threshold + 2 / b < 11
    assert threshold + 3 / b < 13
    print("three-root stock, lower (1e-9)", (10**9 * lower).__floor__())
    print("marked cost, upper (1e-9)", (10**9 * upper).__ceil__())
    print("net at weight threshold 11/2, lower (1e-9)", (10**9 * net).__floor__())


if __name__ == "__main__":
    main()
