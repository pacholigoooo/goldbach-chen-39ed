"""An exact certificate for nested Selberg supports in the central two-prime row."""

from fractions import Fraction as Q
from math import comb, factorial
import argparse

from Chen39CentralTypeIICertificate import (
    A as STOCK_CUTOFF, C as COMPANION_CUTOFF, EULER_HI, EULER_LO,
    LEVEL, LOW_LEVEL, MOMENT_LEVEL, ORIGINAL_BETA, RADIUS, check_euler, log_interval,
    log_odds, main_budgets, marked_integral,
)

# The working two-prime row keeps its own base sieve level. A forward
# sieve with a different level can use its own upper bounds independently.
SHELL_STEP = Q(1, 2000)
EXPONENT_BUFFER = Q(3, 10000)
TYPE_II_EPSILON = Q(1, 10000)


def layered_rate(alpha, stock_cutoff=STOCK_CUTOFF, companion_cutoff=COMPANION_CUTOFF):
    """Return an upper rate and a lower effective increment, both rational."""
    assert Q(2, 5) < alpha < Q(1, 2)
    increment = Q(0)
    count = 0
    for shell in range(1, 100):
        delta = shell * SHELL_STEP
        theta = Q(1, 2) + delta
        radius = RADIUS + delta/2
        previous = radius - SHELL_STEP/2
        hi = Q(1, 10) - 7*delta/5 - EXPONENT_BUFFER
        lo = max(Q(1, 2) + 3*delta - alpha + EXPONENT_BUFFER, Q(37, 100)*hi)
        if lo >= hi:
            break
        assert companion_cutoff < lo < hi < RADIUS
        assert radius - RADIUS < lo
        assert 2*radius + LOW_LEVEL < theta
        assert 7*theta + 5*hi < 4 - 10*TYPE_II_EPSILON
        assert theta + 2*delta - lo + TYPE_II_EPSILON < alpha
        assert Q(1, 2) < 1 - theta + lo - TYPE_II_EPSILON
        log_lo, log_hi = log_interval(hi/lo)
        gain = (1 - 2*companion_cutoff/(previous-hi))*log_lo - log_hi**2/2
        assert gain > 0
        increment += (radius-previous)*gain
        count += 1
    assert count > 0
    upper = EULER_HI * stock_cutoff / (RADIUS - 2*companion_cutoff + increment)
    return upper, increment, count


def p19_budget():
    a, c = STOCK_CUTOFF, COMPANION_CUTOFF
    central_lo, central_hi = Q(469665, 1000000), Q(470335, 1000000)
    old = EULER_HI*a/(RADIUS-2*c)
    terminal, _, _ = layered_rate(ORIGINAL_BETA)
    interior, _, _ = layered_rate(central_lo)
    base, half_mark, triple, model = main_budgets(a, c, Q(32, 5))
    b, cap = Q(49, 250), Q(249, 500)
    reject, order, divisor = 20, 8, 3690
    lower = Q(1, factorial(order))
    for i in range(order):
        lower *= reject - 1/b - i*(1-c/b)
    assert lower - comb(reject-1, order-1)*(1-cap/(order*b))**order > divisor
    numerator = marked_integral(lambda d: model(d+LEVEL-MOMENT_LEVEL), c, b,
                                order, bins=7800, cutoff=cap)
    other = half_mark + triple + 2*numerator/divisor + old*log_odds(a, Q(105, 1000))[1]/2
    old_margin = base - other - old*log_odds(ORIGINAL_BETA, Q(1, 2))[1] - old*log_odds(central_lo, central_hi)[1]
    new_margin = base - other - terminal*log_odds(ORIGINAL_BETA, Q(1, 2))[1] - interior*log_odds(central_lo, central_hi)[1]
    print("P19 three-excision margin using old rate", float(old_margin))
    print("P19 three-excision margin using nested supports", float(new_margin))
    assert old_margin < -Q(38, 100000)
    assert new_margin > Q(2, 100000)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--base", action="store_true", help="recompute the original P19 forward costs")
    args = cli.parse_args()
    check_euler()
    for alpha in [Q(42, 100), Q(44, 100), Q(462, 1000), Q(47, 100), Q(491, 1000)]:
        rate, increment, count = layered_rate(alpha)
        print("lower factor endpoint, shells, effective increment, certified rate upper:",
              float(alpha), count, float(increment), float(rate))
        if alpha >= Q(47, 100):
            assert rate < 4*EULER_LO*STOCK_CUTOFF
    low_rate, _, _ = layered_rate(Q(462, 1000))
    old_lo = EULER_LO*STOCK_CUTOFF/(RADIUS - 2*COMPANION_CUTOFF)
    aggregate_gain = (old_lo - low_rate)*log_odds(Q(462, 1000), Q(1, 2))[0]
    print("certified aggregate cost decrease on [.462,.5]", float(aggregate_gain))
    assert aggregate_gain > Q(9, 10000)
    p17_rate, p17_inc, _ = layered_rate(Q(491, 1000), Q(105, 1000), Q(7, 10000))
    print("P17 terminal rate upper and effective increment lower", float(p17_rate), float(p17_inc))
    assert p17_inc > Q(37, 10000)
    if args.base:
        p19_budget()


if __name__ == "__main__":
    main()

