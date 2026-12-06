"""Outward Franze lower coefficient for three distinct cutoff exponents."""

from argparse import ArgumentParser
from fractions import Fraction as Q

from CheckFranzeResidualBase import DENSITY_SCALE, KERNEL_SCALE, dickman_enclosure
from Chen39CompanionInverseCertificate import ratio_log_upper
from Chen39InteriorExcisionCertificate import TIGHT_EULER_LO


def convolution(rows, count):
    width = ((sum(map(sum, rows))**3).bit_length() + 8) // 8
    size = width * count
    mask = (1 << (8*size)) - 1
    product = 1
    for cells in rows:
        packed = int.from_bytes(
            b"".join(value.to_bytes(width, "little") for value in cells), "little",
        )
        product = (product * packed) & mask
    raw = product.to_bytes(size, "little")
    return [int.from_bytes(raw[i:i+width], "little")
            for i in range(0, size, width)]


def mixed_lower(level, cutoffs, offset, mesh, rho_mesh):
    """Use absolute X logarithmic units in the sieve polynomial."""
    u = (level - max(cutoffs))/2
    count = (u*mesh).__floor__() + 1
    rows_lo, rows_hi = [], []
    for c in cutoffs:
        rho_lo, rho_hi = dickman_enclosure(rho_mesh, (count*rho_mesh/(mesh*c)).__ceil__())
        rows_lo.append([rho_lo[((i+1)*rho_mesh/(mesh*c)).__ceil__()]
                        for i in range(count)])
        rows_hi.append([rho_hi[(i*rho_mesh/(mesh*c)).__floor__()]
                        for i in range(count)])
    mass_lo = convolution(rows_lo, count)
    mass_hi = convolution(rows_hi, count)
    numerator = denominator = 0
    for i, (lo, hi) in enumerate(zip(mass_lo, mass_hi)):
        w_hi = u - Q(i, mesh)
        denominator += (KERNEL_SCALE*(w_hi+offset)).__ceil__()*hi
        w_lo = w_hi - Q(3, mesh)
        if w_lo <= 0:
            continue
        kernel = (w_lo+offset)**2
        for c in cutoffs:
            kernel -= min(c, w_hi)**2/2
            if w_lo < c:
                kernel -= (w_hi+offset)**2*ratio_log_upper(c/w_lo)
        numerator += (KERNEL_SCALE*kernel).__floor__()*(lo if kernel >= 0 else hi)

    c1, c2, c3 = cutoffs
    density_scale = (DENSITY_SCALE*mesh)**3*c1*c2*c3
    delta = Q(4, mesh)
    edge = u**2/(2*c1*c2*c3)*(
        3*delta**3/6 + (offset+delta)**2*delta*sum(
            1+ratio_log_upper(c/delta) for c in cutoffs
        )
    )
    integrals_scale = density_scale*KERNEL_SCALE
    top = numerator/integrals_scale - edge
    bottom = denominator/integrals_scale
    assert top > 0
    return TIGHT_EULER_LO**3*top/bottom**2


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cutoffs", type=Q, nargs="*", default=list(map(Q, (".076", ".076", ".024"))))
    parser.add_argument("--level", type=Q, default=Q(".4993"))
    parser.add_argument("--offset", type=Q, default=Q(".015"))
    parser.add_argument("--mesh", type=int, default=20000)
    parser.add_argument("--rho-mesh", type=int, default=4000)
    args = parser.parse_args()
    assert len(args.cutoffs) == 3
    lower = mixed_lower(args.level, args.cutoffs, args.offset, args.mesh, args.rho_mesh)
    print("normalized lower, units 1e-9", (10**9 * lower).__floor__())


if __name__ == "__main__":
    main()
