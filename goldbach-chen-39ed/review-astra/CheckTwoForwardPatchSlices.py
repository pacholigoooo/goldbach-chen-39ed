"""Lower sums for the two three-label improvements in Ratliff v4, §§4–5.

Work on the physical exponent grid. The NumPy arrays span one t-slice at
a time. All inequalities, function enclosures and contributions are integer.
"""
from argparse import ArgumentParser
from pathlib import Path
from sys import path

import numpy as np

# Use the existing rational enclosure for U = s exp(-gamma) F(s)/2.
import sys
sys.dont_write_bytecode = True
path.insert(0, str(Path(__file__).resolve().parents[1] / "normal-sol"))
from CheckRatliffOrdinaryShiftSol import PATCH_UNITS, UPPER_TABLE_MESH, patch_upper_table


FUNCTION_UNITS = 2**24
CELL_UNITS = 2**45
MAX_S = 8


def make_table():
    grid = UPPER_TABLE_MESH
    lo, hi = patch_upper_table()
    lower = np.zeros(MAX_S * grid + 1, dtype=np.int64)
    upper = lower.copy()
    for j in range(grid, MAX_S * grid + 1):
        numerator = 2 * grid * FUNCTION_UNITS
        denominator = PATCH_UNITS * j
        lower[j] = numerator * lo[j] // denominator
        upper[j] = (numerator * hi[j] + denominator - 1) // denominator
    return lower, upper


def credits(size, patch, table):
    # i,j,k are the lower integer endpoints of t,u,v respectively, in units 1/size.
    assert 350 <= size <= 12000
    full = 56 * size
    grid = UPPER_TABLE_MESH
    lo, hi = table
    lower_t, upper_t = ((size // 7, (size + 3) // 4) if patch == "marked"
                        else (size // 15, (size + 6) // 7))
    first, last = size // 50, (size + 6) // 7 + 1
    j = np.arange(first, last + 1, dtype=np.int64)[:, None]
    k = np.arange(first, last + 1, dtype=np.int64)[None, :]
    u, v = 56 * j, 56 * k
    uh, vh = u + 56, v + 56
    strict_order = vh < u
    # Bound the int64 intermediates, including the area numerator.
    assert 2 * FUNCTION_UNITS * size * (CELL_UNITS // FUNCTION_UNITS) < 2**63
    assert 2 * grid * full**2 < 2**63
    assert (size // 4 + 2) * (last + 1)**3 < 2**63
    total = 0
    used = 0
    for i in range(lower_t, upper_t):
        t, th = 56 * i, 56 * (i + 1)
        if patch == "marked":
            if 7 * t <= full or 4 * th >= full:
                continue
            selected = strict_order & (6 * uh < full - th)
            baseline_min = (full + t) // 2
            base_residual_max = (full - t) // 2 - u - v
            # §A.1 rows 1–5, separately taking the adverse endpoint of each affine piece.
            row1 = np.minimum(u // 2, (full - 4 * th - 3 * uh) // 2)
            row2 = np.minimum((u + v) // 2, (full - 4 * th - 3 * uh - 3 * vh) // 2)
            row3 = np.minimum((full - 4 * th - 3 * vh) // 8, (full - th - 4 * uh) // 2)
            row4 = np.minimum(v // 2, (full - 4 * th - 3 * vh) // 2)
            row5 = np.minimum((u + v - th) // 2, (full - th - 3 * uh - 3 * vh) // 2)
            row4 = np.where(baseline_min + row4 - 1 > th + 2 * uh + vh, row4, 0)
            row5 = np.where(baseline_min + row5 - 1 > 2 * th + uh + vh, row5, 0)
            upgrade = np.maximum(np.maximum(row1, row2), np.maximum(row3, np.maximum(row4, row5))) - 1
        else:
            if 7 * th >= full:
                continue
            selected = strict_order & (uh < t)
            baseline_min = 4 * full // 7
            base_residual_max = baseline_min - t - u - v

            def subset(low, high):
                return np.minimum((low - full // 7) // 2, (6 * full // 7 - 3 * high) // 2)

            row1 = subset(t + u, th + uh)
            row2 = subset(t + u + v, th + uh + vh)
            row3 = subset(t + v, th + vh)
            row4 = subset(u + v, uh + vh)
            row3 = np.where(baseline_min + row3 - 1 > th + 2 * uh + vh, row3, 0)
            row4 = np.where(baseline_min + row4 - 1 > 2 * th + uh + vh, row4, 0)
            upgrade = np.maximum(np.maximum(row1, row2), np.maximum(row3, row4)) - 1

        # For D(s,h)=F(s)-F(s+h), use s=E_max/v_min and h=upgrade/v_max.
        # F decreases, so round the first argument up and the second one down.
        top = (grid * base_residual_max + v - 1) // v
        later = grid * (base_residual_max * vh + upgrade * v) // (v * vh)
        selected = selected & (upgrade > 0) & (top >= grid) & (top <= MAX_S * grid)
        if not selected.any():
            continue
        assert (later[selected] >= grid).all()
        change = np.zeros_like(top)
        change[selected] = np.maximum(
            0, lo[top[selected]] - hi[np.minimum(later[selected], MAX_S * grid)]
        )
        # Cell volume times the minimum of 1/(t*u*v^2) is
        # size/((i+1)(j+1)(k+1)^2).
        denominator = (i + 1) * (j + 1) * (k + 1)**2
        contributions = change * (size * (CELL_UNITS // FUNCTION_UNITS)) // denominator
        # The sum on a whole slice is also bounded, separately from the array products.
        assert int(contributions.max()) * contributions.size < 2**63
        total += int(contributions.sum())
        used += int(np.count_nonzero(contributions))
    return total, used


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--mesh", type=int, default=2400)
    args = cli.parse_args()
    table = make_table()
    for name in ("marked", "initial"):
        units, cells = credits(args.mesh, name, table)
        print(f"{name}: {cells} positive disjoint cells, exact lower {units}/{CELL_UNITS}, "
              f"decimal lower {units * 10**10 // CELL_UNITS}/10^10", flush=True)

