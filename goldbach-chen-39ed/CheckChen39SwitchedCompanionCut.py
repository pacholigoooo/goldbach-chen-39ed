"""Rational lower bounds for the Type II saving on ordered three-prime boxes."""
from fractions import Fraction as Q
from functools import lru_cache
from math import floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "fast-sol"))
from CheckChen39SegmentedSecondPrime import forward_lower, mark_upper, reverse_upper


LEVEL = Q(".49998")
RADIUS = LEVEL / 2
MARGIN = Q(".0003")
LOW_BUDGET = Q(".000009")
EPSILON = Q(".00002")
ACCURACY = 10**12
ANGLE_GRID = 2000


def downward(value):
    return Q(floor(ACCURACY * value), ACCURACY)


def price_cut(n_lo, n_hi):
    extra = Q(0)
    for layer in range(1, 100):
        radius = RADIUS + Q(layer, 4000)
        theta = 2 * radius + Q(".00001")
        low = max(3*theta - 1 - n_lo, n_hi - 1 + theta, radius-RADIUS) + MARGIN
        high = (4-7*theta) / 5 - MARGIN
        if low >= high:
            continue
        assert 2*radius + LOW_BUDGET < theta
        assert 7*theta + 5*high < 4-10*EPSILON
        assert 3*theta-1-low + EPSILON < n_lo
        assert n_hi < 1-theta+low - EPSILON
        assert low > radius-RADIUS and 2*high < RADIUS
        # A subinterval of (low, high] of harmonic length lam exists.
        lam = min(Q(1), 2*(high-low)/(high+low))
        extra += downward(lam*(1-lam/2)/4000)
    return downward(extra/(RADIUS+extra))


@lru_cache(maxsize=None)
def cut_for_largest_exponent(lower_tick):
    zlo = Q(lower_tick, ANGLE_GRID)
    zhi = zlo + Q(2, ANGLE_GRID)
    if (zlo+zhi)/2 < Q(1, 2):
        return price_cut(1-zhi, 1-zlo)
    return price_cut(zlo, zhi)


def triple_saving(eta, mark_end):
    assert (eta*ANGLE_GRID).denominator == (mark_end*ANGLE_GRID).denominator == 1
    start, end_mark = int(eta*ANGLE_GRID), int(mark_end*ANGLE_GRID)
    total = 0
    cells = 0
    for x in range(start, ANGLE_GRID//3):
        point_weight = Q(1, 2) if x < end_mark else Q(1)
        for y in range(max(x+1, end_mark), (ANGLE_GRID-x-3)//2 + 1):
            z_lo, z_hi = ANGLE_GRID-x-y-2, ANGLE_GRID-x-y
            assert x+1 <= y and y+1 <= z_lo
            discount = cut_for_largest_exponent(z_lo)
            # dx dy/(x*y*z) on the whole cell, using separate upper endpoints.
            mass_bound = Q(ANGLE_GRID, (x+1)*(y+1)*z_hi)
            total += floor(ACCURACY*mass_bound*point_weight*discount)
            cells += discount > 0
    return Q(total, ACCURACY), cells


def verify(eta, mark_end):
    assert eta + 4*mark_end > 1
    bands = [(eta, mark_end, Q(1, 2)), (mark_end, Q(1), Q(0))]
    main = forward_lower(eta, LEVEL)
    cost = mark_upper(eta, LEVEL, eta, mark_end)/2
    reverse = [reverse_upper(eta, bands, k) for k in (3, 4)]
    saving, cells = triple_saving(eta, mark_end)
    # Costs include both sieve approximation errors and the exchanged price.
    roundoff = Q(1, 100000)
    net = (1-roundoff)*main-(1+roundoff)*(cost+sum(reverse))+(1-roundoff)*saving
    assert net > Q(".0001"), (eta, mark_end, float(net))
    for name, value in (("forward_lower", main), ("mark_upper", cost),
                        ("three_upper", reverse[0]), ("four_upper", reverse[1]),
                        ("three_saving_lower", saving), ("net_lower", net)):
        print(name, float(value), "lower_ticks" if name.endswith("lower") else "upper_ticks",
              floor(value*ACCURACY) if name.endswith("lower") else -floor(-value*ACCURACY))
    print("positive_three_factor_cells", cells)


if __name__ == "__main__":
    verify(Q(".172"), Q(".229"))
