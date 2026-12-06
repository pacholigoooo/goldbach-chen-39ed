"""Exact sieve budgets after deleting the almost balanced t-semiprimes."""
from fractions import Fraction as Q
from math import comb, factorial

from Chen39PrimeQTwoCompanionsCertificate import LEVEL, main_budgets
from Chen39CofactorP2MomentCertificate import (
    EULER_HI, LEVEL as OLD_LEVEL, check_euler, log_interval, marked_integral,
)


def check():
    check_euler()
    a, c = Q(13, 125), Q(1, 1000)
    b, cap = Q(49, 250), Q(249, 500)
    alpha, beta = Q(21, 200), Q(491, 1000)
    order, reject, divisor = 8, 20, 3690
    assert a < alpha < Q(1, 3) < beta < Q(1, 2)
    assert 2*cap+(reject-2*order)*c == 1 and cap < LEVEL and cap < OLD_LEVEL

    base, t_mark, switch, upper = main_budgets(a, c, Q(32, 5))
    lower = Q(1, factorial(order))
    for i in range(order):
        lower *= reject-1/b-i*(1-c/b)
    removed = comb(reject-1, order-1)*(1-cap/(order*b))**order
    assert lower-removed > divisor

    numerator = marked_integral(lambda d: upper(d+LEVEL-OLD_LEVEL), c, b,
                                order, bins=7800, cutoff=cap)
    both = 2*numerator/divisor
    pair_log = log_interval((1-beta)/beta)[1]
    large_small_factor = 2*EULER_HI*a*pair_log/(LEVEL-4*c)
    # These t have a cube-root marker already, so the positive point weight
    # is at most one half. This pays half the separate two-prime switched row.
    small_log = log_interval(alpha*(1-a)/(a*(1-alpha)))[1]
    very_small_factor = EULER_HI*a*small_log/(LEVEL-4*c)
    margin = base-t_mark-switch-both-large_small_factor-very_small_factor
    print("baseline, t-mark, triple switch, both moments, near-square and smaller-factor debits:",
          *(float(x) for x in (base, t_mark, switch, both, large_small_factor, very_small_factor)))
    print("certified remaining normalized mass for t-prime or band-semiprime:", float(margin))
    assert large_small_factor < Q(27, 1000)
    assert very_small_factor < Q(41, 10000)
    assert margin > Q(162, 100000)


if __name__ == "__main__":
    check()
