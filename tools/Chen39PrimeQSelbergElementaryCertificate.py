"""Three-color Selberg certificate using only the elementary logarithmic density bound."""

from fractions import Fraction

from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH
from Chen39PrimeQTwoCompanionsCertificate import check, log_interval


def elementary_density_envelope():
    """Bound (1 - max(log u, 0))_+ from below on each right-endpoint bin."""
    mesh = RHO_MESH
    scale = OUTPUT_SCALE
    density = [scale] * (mesh + 1)
    for index in range(mesh + 1, 3 * mesh + 1):
        _, log_upper = log_interval(Fraction(index, mesh), terms=8)
        lower = (1 - log_upper) * scale
        density.append(max(0, lower.numerator // lower.denominator))

    prefix = [0]
    for mass in density[1:]:
        prefix.append(prefix[-1] + mass)
    return density, prefix


if __name__ == "__main__":
    baseline, t_debit, switch_debit, companions, margin = check(elementary_density_envelope)
    assert baseline > Fraction(998667848818, 10**12)
    assert t_debit < Fraction(792797670686, 10**12)
    assert switch_debit < Fraction(180250834509, 10**12)
    assert companions < Fraction(24985810421, 10**12)
    assert margin > Fraction(63353, 10**8)
