"""Outward Franze lower and single-label Selberg upper in the .075 rough unit."""

from argparse import ArgumentParser
from fractions import Fraction as Q

from CheckFranzeResidualBase import (
    DENSITY_SCALE, LINEAR_OFFSET, certified_coefficient, cube_prefix,
    dickman_enclosure,
)
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, TIGHT_EULER_LO, log_interval


def debit_table(level, cutoff, start, step, mesh, upper=True):
    """Integrate upper envelopes of 3 a^3 x^-4 F_Selberg((D-x)/x)."""
    rightmost_cutoff = (level / start - 1) / 2
    count = (rightmost_cutoff * mesh).__floor__() + 1
    rho_lo, rho_hi = dickman_enclosure(mesh, count + 1)
    cells = rho_lo[1:] if upper else rho_hi[:-1]
    width = ((sum(cells)**3).bit_length() + 8) // 8
    total = 0
    prefix = [0]
    for mass in cube_prefix(cells, width, count):
        total += mass
        prefix.append(total)

    debits = {cutoff: Q(0)}
    right = cutoff
    scale = 10**12
    while right > start:
        left = max(start, right - step)
        bound = ((level/(right if upper else left) - 1) * mesh / 2).__floor__()
        cdf_mass = prefix[bound - 2 if upper else bound + 1]
        assert cdf_mass > 0
        euler = TIGHT_EULER_HI if upper else TIGHT_EULER_LO
        selberg = euler**3 * (DENSITY_SCALE * mesh)**3 / cdf_mass
        debit = cutoff**3 * (1/left**3 - 1/right**3) * selberg
        rounded = (scale * debit).__ceil__() if upper else (scale * debit).__floor__()
        debits[left] = debits[right] + Q(rounded, scale)
        right = left
    return debits


def franze_upper(level, c_lo, c_hi, mesh, mass_lo, mass_hi):
    """Upper envelope of the same functional for every c in one cell."""
    u_lo, u_hi = ((level/c - 1)/2 for c in (c_hi, c_lo))
    a = LINEAR_OFFSET
    scale = 10**10
    numerator = denominator = 0
    for index in range((u_hi*mesh).__floor__() + 1):
        w_hi = u_hi - Q(index, mesh)
        w_lo = max(0, u_lo - Q(index+3, mesh))
        term = (w_hi+a)**2 - Q(3, 2)*min(w_lo, 1)**2
        if 0 < w_hi < 1:
            ratio = 1/w_hi
            shifts = 0
            while ratio > 2:
                ratio /= 2
                shifts += 1
            term -= 3*(w_lo+a)**2*(
                shifts*log_interval(Q(2), terms=10)[0] +
                log_interval(ratio, terms=10)[0]
            )
        mass = mass_hi[index] if term >= 0 else mass_lo[index]
        if w_lo == 0 and term < 0:
            mass = 0
        numerator += (scale*term).__ceil__() * mass
        if w_lo > 0:
            denominator += (scale*(w_lo+a)).__floor__() * mass_lo[index]
    return TIGHT_EULER_HI**3 * Q(numerator * scale * (DENSITY_SCALE*mesh)**3,
                                 denominator**2)


def upper_cells(level, cutoff, start, step, mesh):
    debits = debit_table(level, cutoff, start, step, mesh, upper=False)
    count = (((level/start-1)/2)*mesh).__floor__() + 1
    rho_lo, rho_hi = dickman_enclosure(mesh, count+1)
    width = ((sum(rho_hi)**3).bit_length()+8)//8
    mass_lo = cube_prefix(rho_lo[1:], width, count)
    mass_hi = cube_prefix(rho_hi[:-1], width, count)
    cells = []
    for left, right in zip(sorted(debits), sorted(debits)[1:]):
        upper = (cutoff/left)**3 * franze_upper(
            level, left, right, mesh, mass_lo, mass_hi,
        ) - debits[right]
        cells.append((upper, left, right))
    return max(cells)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mesh", type=int, default=2000)
    parser.add_argument("--step", type=Q, default=Q(".0005"))
    parser.add_argument("--c0", type=Q, nargs="*")
    parser.add_argument("--upper", action="store_true")
    args = parser.parse_args()
    level, cutoff, start = Q(".4998"), Q(".075"), Q(".06")
    if args.upper:
        upper, left, right = upper_cells(level, cutoff, start, args.step, args.mesh)
        print("upper on all cells", (10**9*upper).__ceil__(), left, right)
        return
    debits = debit_table(level, cutoff, start, args.step, args.mesh)
    scale = 10**9
    rows = []
    for c0 in args.c0 or sorted(debits):
        lower = (cutoff/c0)**3 * certified_coefficient(level, c0, args.mesh)
        value = lower - debits[c0]
        rows.append((value, c0))
        print(c0, (scale*lower).__floor__(), (scale*debits[c0]).__ceil__(),
              (scale*value).__floor__(), flush=True)
    value, c0 = max(rows)
    print("best grid point", c0, (scale*value).__floor__(), "in 1e-9 units")


if __name__ == "__main__":
    main()
