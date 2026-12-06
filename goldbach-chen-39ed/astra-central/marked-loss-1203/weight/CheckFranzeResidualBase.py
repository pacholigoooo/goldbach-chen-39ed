"""Outward integer certificate for Franze's dimension-three Lambda^2 Lambda^- sieve.

See Franze, J. Number Theory 131 (2011), section 3. Run with Python -S -B.
The certificate bounds the Franze functional, not the DHR lower function.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path[:0] = [
    str(ROOT / "tools"),
    str(ROOT / "goldbach-chen-39ed" / "astra-central" / "weight-part"),
]
from Chen39CompanionInverseCertificate import ratio_log_upper
from Chen39InteriorExcisionCertificate import TIGHT_EULER_LO

DENSITY_SCALE = 10**9
KERNEL_SCALE = 10**12
REPORT_SCALE = 10**9
LINEAR_OFFSET = Q(".262761")
DEFAULT_LEVELS = (".493", ".494", ".498", ".4995", ".4998")


def dickman_enclosure(mesh, stop):
    """Enclose rho at grid endpoints using rho'(x)=-rho(x-1)/x."""
    lower = [DENSITY_SCALE] * (stop + 1)
    upper = lower.copy()
    for i in range(mesh + 1, stop + 1):
        derivative_upper = -(-upper[i - mesh - 1] // (i - 1))
        derivative_lower = lower[i - mesh] // i
        lower[i] = max(0, lower[i - 1] - derivative_upper)
        upper[i] = upper[i - 1] - derivative_lower
        assert 0 <= lower[i] <= upper[i] <= upper[i - 1]
    return lower, upper


def cube_prefix(cells, width, count):
    """Coefficients of the integral polynomial cube, truncated before unpacking."""
    packed = int.from_bytes(
        b"".join(value.to_bytes(width, "little") for value in cells), "little"
    )
    size = width * count
    modulo = 1 << (8 * size)
    packed_cube = pow(packed, 3, modulo).to_bytes(size, "little")
    return [int.from_bytes(packed_cube[i:i + width], "little")
            for i in range(0, size, width)]


def integrals(level, cutoff=Q(".075"), mesh=2000):
    """Lower numerator and upper normalizer, both without e^(-3 gamma)."""
    u = (level / cutoff - 1) / 2
    n = (u * mesh).__floor__()
    assert n > mesh + 3
    rho_lo, rho_hi = dickman_enclosure(mesh, n + 1)
    # Three monotone step densities. This radix precludes coefficient carries.
    width = ((sum(rho_hi)**3).bit_length() + 8) // 8
    mass_lo = cube_prefix(rho_lo[1:], width, n + 1)
    mass_hi = cube_prefix(rho_hi[:-1], width, n + 1)
    numerator = denominator = 0
    for index, (lo_mass, hi_mass) in enumerate(zip(mass_lo, mass_hi)):
        w_hi = u - Q(index, mesh)
        denominator += (KERNEL_SCALE * (w_hi + LINEAR_OFFSET)).__ceil__() * hi_mass
        w_lo = w_hi - Q(3, mesh)
        if w_lo <= 0:
            continue
        # P(w)^2 - 3/2 min(w,1)^2 + 3 P(w)^2 log(min(w,1)).
        # Positive and negative contributions use different cell corners.
        kernel_lower = (w_lo + LINEAR_OFFSET)**2 - Q(3, 2)*min(1, w_hi)**2
        if w_lo < 1:
            kernel_lower -= 3*(w_hi + LINEAR_OFFSET)**2*ratio_log_upper(1/w_lo)
        mass = lo_mass if kernel_lower >= 0 else hi_mass
        numerator += (KERNEL_SCALE * kernel_lower).__floor__() * mass

    # Omitted boxes intersect w=0, so any admissible point in them has 0<=w<=3/mesh.
    # Use the looser 4/mesh and the simplex density v^2/2 for the unsigned edge.
    delta = Q(4, mesh)
    assert delta < 1
    edge = u**2/2 * (
        delta**3/2 + 3*(LINEAR_OFFSET + delta)**2
        *delta*(1 + ratio_log_upper(1/delta))
    )
    units = KERNEL_SCALE * (DENSITY_SCALE * mesh)**3
    lower_numerator = Q(numerator, units) - edge
    upper_normalizer = Q(denominator, units)
    assert lower_numerator > 0
    return lower_numerator, upper_normalizer


def certified_coefficient(level, cutoff=Q(".075"), mesh=2000):
    lower_numerator, upper_normalizer = integrals(level, cutoff, mesh)
    return TIGHT_EULER_LO**3 * lower_numerator / upper_normalizer**2


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("levels", nargs="*", default=DEFAULT_LEVELS)
    parser.add_argument("--cutoff", type=Q, default=Q(".075"))
    parser.add_argument("--mesh", type=int, default=2000)
    args = parser.parse_args()
    assert args.mesh >= 10
    print("level depth numerator-down normalizer-up coefficient-down (units 1e-9)")
    for level in map(Q, args.levels):
        numerator, normalizer = integrals(level, args.cutoff, args.mesh)
        coefficient = TIGHT_EULER_LO**3 * numerator / normalizer**2
        print(level, level/args.cutoff, (REPORT_SCALE*numerator).__floor__(),
              (REPORT_SCALE*normalizer).__ceil__(),
              (REPORT_SCALE*coefficient).__floor__())


if __name__ == "__main__":
    main()

