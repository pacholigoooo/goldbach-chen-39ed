"""Exact constants for the signed second von Mangoldt test in the physical row."""

from fractions import Fraction as Q
from math import comb

from Chen39CentralTypeIICertificate import EULER_HI, LEVEL, check_euler, log_odds


A = Q(105, 1000)
C = Q(1, 1000)
BETA = Q(491, 1000)
MARK = (1-A)/3
LOW_GAP = (Q(29, 100), Q(296, 1000))
HIGH_GAP = (Q(2, 5), Q(401, 1000))
BANDS = [(A, LOW_GAP[0]), (LOW_GAP[1], HIGH_GAP[0]), (HIGH_GAP[1], BETA)]


def second_mangoldt_integral(exponent, lo, hi):
    """Integrate [2x(1-x)]^k dx/[x(1-x)] exactly for positive integer k."""
    assert 1 <= exponent and 0 <= lo < hi <= Q(1, 2)
    return 2**exponent * sum((-1)**j * comb(exponent-1, j)
                             * (hi**(exponent+j)-lo**(exponent+j))/(exponent+j)
                             for j in range(exponent))


def signed_ratio(semi_weight):
    return (semi_weight-1)/(semi_weight+1)


def companion_integral(j, ell):
    """Full density integral for P(z)=z^j(2z-1)^ell at z=2x(1-x)."""
    return Q(1, 2**(2*j-1)) * sum(Q((-1)**h * comb(2*j-1, h), 4*ell+2*h+1)
                                   for h in range(2*j))


def main():
    check_euler()
    low = [(A, LOW_GAP[0]), (LOW_GAP[1], MARK)]
    high = [(MARK, HIGH_GAP[0]), (HIGH_GAP[1], BETA)]
    half_lo = sum(log_odds(lo, hi)[0] / 2 for lo, hi in low)
    half_hi = sum(log_odds(lo, hi)[1] / 2 for lo, hi in low)
    mark_lo = half_lo + sum(log_odds(lo, hi)[0] for lo, hi in high)
    mark_hi = half_hi + sum(log_odds(lo, hi)[1] for lo, hi in high)
    assert signed_ratio(mark_lo) > Q(1818, 10000)
    assert signed_ratio(mark_hi) < Q(18181, 100000)
    mangoldt = sum(second_mangoldt_integral(1, lo, hi) for lo, hi in BANDS)
    print("sorted physical comparison odds and signed ratio (second Mangoldt):",
          mangoldt, signed_ratio(mangoldt), float(signed_ratio(mangoldt)))
    print("sorted physical comparison signed ratio (half mark), outward bounds:",
          float(signed_ratio(mark_lo)), float(signed_ratio(mark_hi)))
    assert mangoldt == Q(379, 500)

    semirate = 2*EULER_HI*A/(LEVEL-4*C)
    for k, upper in [(1, Q(583, 1000)), (4, Q(412, 10000)), (10, Q(392, 1000000))]:
        fee = semirate*second_mangoldt_integral(k, A, BETA)
        floor = (2*A*(1-A))**k
        assert fee < upper
        print("power, whole central fee upper, floor of weight on surviving semis:",
              k, float(fee), float(floor))

    radius = LEVEL/2
    strict_rate = 2*EULER_HI**2*A*C/(radius-C)**2
    assert strict_rate < Q(1076, 100000)
    for j, ell in [(1, 0), (2, 1), (2, 2), (2, 3), (3, 3)]:
        integral = companion_integral(j, ell)
        fee = strict_rate*integral
        print("j, ell, false companion integral, normalized upper cost:",
              j, ell, integral, float(fee))
        assert integral > 0 and fee < Q(4, 1000)
        if (j, ell) == (2, 2):
            assert fee < Q(4, 1000000)


if __name__ == "__main__":
    main()
