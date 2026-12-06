"""Outward rational bounds for the central two-prime stock.

Use --base to re-evaluate the original P19 forward and companion budgets.
The default mode verifies the new modulus geometry and probability gain.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from Chen39CofactorP2MomentCertificate import (
    EULER_HI, EULER_LO, LEVEL as MOMENT_LEVEL, check_euler, log_interval,
    marked_integral,
)
from Chen39PrimeQTwoCompanionsCertificate import LEVEL, main_budgets


LOW_LEVEL = Q(1, 20000)
RADIUS = LEVEL / 2
EXTENDED_RADIUS = Q(2529, 10000)
TAG_LO = Q(61, 1000)
TAG_HI = Q(80, 1000)
DELTA_MAX = Q(6, 1000)
FACTOR_LO = Q(462, 1000)
FACTOR_HI = Q(5, 10)
A = Q(13, 125)
C = Q(1, 1000)
BAND_LO, BAND_HI = Q(46972, 100000), Q(47028, 100000)
ORIGINAL_BETA = Q(491, 1000)


def log_odds(lo, hi):
    return log_interval(hi * (1 - lo) / (lo * (1 - hi)))


def modulus_geometry():
    # These strict margins absorb fixed factors, dyadic constants, logs
    # and the epsilon in Proposition 5.3.
    theta = Q(1, 2) + DELTA_MAX
    assert 2 * EXTENDED_RADIUS + LOW_LEVEL < theta
    assert EXTENDED_RADIUS - RADIUS < TAG_LO
    assert C < TAG_LO < TAG_HI < RADIUS
    eps = Q(1, 10000)
    assert 7 * theta + 5 * TAG_HI < 4 - 10 * eps
    assert theta + 2 * DELTA_MAX - TAG_LO + eps < FACTOR_LO
    # The first tagged variable on the fully labelled terminal row may
    # be up to X^(1-beta). Proposition 5.3 covers that too.
    assert 1 - ORIGINAL_BETA < 1 - theta + TAG_LO - eps
    assert FACTOR_LO < BAND_LO < BAND_HI < ORIGINAL_BETA < FACTOR_HI
    # The stricter fully uniform proposition also covers this subinterval.
    assert 6 * DELTA_MAX < TAG_LO
    assert TAG_HI < Q(1, 10) - 3 * DELTA_MAX
    assert Q(477, 1000) < Q(1, 2) - 3 * DELTA_MAX


def rates(a=A, c=C):
    log_lo, log_hi = log_interval(TAG_HI / TAG_LO)
    tag_gain = (1 - 2 * c / (RADIUS - TAG_HI)) * log_lo - log_hi**2 / 2
    increment = (EXTENDED_RADIUS - RADIUS) * tag_gain
    assert increment > Q(69, 100000)
    denominator = RADIUS - 2 * c + increment
    enhanced = EULER_HI * a / denominator
    old_hi = EULER_HI * a / (RADIUS - 2 * c)
    old_lo = EULER_LO * a / (RADIUS - 2 * c)
    # Compare even with the old mean-Dickman formula extrapolated to
    # exact level 1/2 in the same three-colour model.
    barrier_lo = EULER_LO * a / (Q(1, 4) - 2 * c)
    return enhanced, old_hi, old_lo, barrier_lo, increment


def check_full_budget(rate):
    base, half_mark, triple, upper = main_budgets(A, C, Q(32, 5))
    order, reject, threshold = 8, 20, 3690
    mark_top, cap = Q(49, 250), Q(249, 500)
    lower = Q(1, factorial(order))
    for j in range(order):
        lower *= reject - 1 / mark_top - j * (1 - C / mark_top)
    assert 2 * cap + (reject - 2 * order) * C == 1
    assert lower - comb(reject - 1, order - 1) * (1 - cap / (order * mark_top))**order > threshold
    numerator = marked_integral(lambda d: upper(d + LEVEL - MOMENT_LEVEL),
                                C, mark_top, order, bins=7800, cutoff=cap)
    companions = 2 * numerator / threshold
    old_rate = EULER_HI * A / (RADIUS - 2 * C)
    small = old_rate * log_odds(A, Q(105, 1000))[1] / 2
    terminal_log = log_odds(ORIGINAL_BETA, Q(1, 2))[1]
    interior_log = log_odds(BAND_LO, BAND_HI)[1]
    old_margin = base - half_mark - triple - companions - small - old_rate * terminal_log
    new_margin = base - half_mark - triple - companions - small - rate * (terminal_log + interior_log)
    print("P19 old budget after both ends", float(old_margin))
    print("P19 old budget with interior row", float(old_margin - old_rate * interior_log))
    print("P19 upgraded budget with all three deletions", float(new_margin))
    assert old_margin > Q(162, 100000)
    assert old_margin - old_rate * interior_log < 0
    assert new_margin > Q(1, 100000)


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--base", action="store_true", help="recompute the underlying P19 certificate")
    args = cli.parse_args()
    check_euler()
    modulus_geometry()
    enhanced, old_hi, old_lo, barrier_lo, gain = rates()
    entire = log_odds(FACTOR_LO, FACTOR_HI)
    central = log_odds(BAND_LO, BAND_HI)
    terminal = log_odds(ORIGINAL_BETA, FACTOR_HI)
    print("certified effective radius increment >", float(gain))
    print("old-rate upper, enhanced upper, half-level formula lower", *(float(v) for v in (old_hi, enhanced, barrier_lo)))
    print("rate decrease certified >", float(old_lo - enhanced))
    print("aggregate bound decrease on [.462,.500] >", float((old_lo - enhanced) * entire[0]))
    print("enhanced upper debits for terminal and interior", float(enhanced * terminal[1]), float(enhanced * central[1]))
    assert enhanced < Q(746, 1000)
    assert old_lo - enhanced > Q(19, 10000)
    assert barrier_lo - enhanced > Q(16, 10000)
    assert (old_lo - enhanced) * entire[0] > Q(29, 100000)
    if args.base:
        check_full_budget(enhanced)


if __name__ == "__main__":
    main()

