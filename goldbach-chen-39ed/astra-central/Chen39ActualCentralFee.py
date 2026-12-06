"""Outward rational bounds for the whole central cost on the true right masks."""

from fractions import Fraction as Q

from Chen39CentralTypeIICertificate import EULER_HI, LEVEL, check_euler, log_interval
from Chen39DirectedParityCertificate import A, BETA, C, MARK, companion_integral, second_mangoldt_integral


RADIUS = LEVEL / 2


def log_upper(ratio):
    """Reduce to [1,2] before applying the atanh power series."""
    assert ratio >= 1
    k = 0
    while ratio > 2:
        ratio /= 2
        k += 1
    return k * log_interval(Q(2))[1] + log_interval(ratio)[1]


def odds_integral(lo, hi):
    return log_upper(hi * (1-lo) / (lo * (1-hi)))


def three_prime_factor():
    return 6 * EULER_HI**3 * A * C**2


def unlabelled_rate(h):
    assert C < h < RADIUS
    return 2 * EULER_HI**2 * A * C**2 / (h * (RADIUS-h)**2)


def labelled_rate(h):
    """Integral dx/[x(R-x/2)^3], in y=x/(2R) coordinates."""
    lo, hi = C/(2*RADIUS), h/(2*RADIUS)

    def rational_part(y):
        return 1/(1-y) + 1/(2*(1-y)**2)

    integral = odds_integral(lo, hi) + rational_part(hi) - rational_part(lo)
    return three_prime_factor() * integral / RADIUS**3


def weighted_labelled_rate(h):
    """Integral 2(1-x)dx/(R-x/2)^3 when the true v=P2 retains j(v)."""
    def primitive(x):
        z = RADIUS - x/2
        return 2*(1-2*RADIUS)/z**2 + 8/z

    return three_prime_factor() * (primitive(h)-primitive(C))


def main():
    check_euler()
    h_count, h_weight = Q(35, 1000), Q(73, 1000)
    unweighted = unlabelled_rate(h_count) + labelled_rate(h_count)
    weighted = unlabelled_rate(h_weight) + weighted_labelled_rate(h_weight)
    full_odds = odds_integral(A, BETA)
    half_mark = odds_integral(A, MARK)/2 + odds_integral(MARK, BETA)
    whole_fee = unweighted * full_odds
    marked_fee = unweighted * half_mark
    directed_fee = weighted * companion_integral(2, 2)
    plain_rate = 2 * EULER_HI * A/(LEVEL-4*C)
    strict_two_rate = 2 * EULER_HI**2 * A*C/(RADIUS-C)**2
    assert unweighted < Q(12736, 10**7)
    assert weighted < Q(332, 10**6)
    assert whole_fee < Q(2684, 10**6)
    assert marked_fee < Q(1900, 10**6)
    assert directed_fee < Q(1032, 10**10)
    print("unweighted high / tagged / total rate upper:",
          *(float(v) for v in (unlabelled_rate(h_count), labelled_rate(h_count), unweighted)))
    print("whole central unweighted / half-marked fee upper:", float(whole_fee), float(marked_fee))
    print("j(v) high / tagged / total rate upper:",
          *(float(v) for v in (unlabelled_rate(h_weight), weighted_labelled_rate(h_weight), weighted)))
    print("j(v) times j(t), whole central fee upper:", float(weighted*second_mangoldt_integral(1, A, BETA)))
    print("directed false-u fee upper:", float(directed_fee))
    print("previous one-deep and two-deep rate upper:", float(plain_rate), float(strict_two_rate))
    print("exact weighted false-u relative factor:", float(weighted/strict_two_rate))


if __name__ == "__main__":
    main()
