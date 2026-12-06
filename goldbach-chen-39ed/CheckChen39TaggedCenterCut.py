"""Rational sieve credit for t=q+6 on tagged right rows, including a four-prime switch."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import ceil, factorial, floor, prod

from CheckChen39SwitchedCompanionCut import (
    LEVEL, RADIUS, EPSILON, LOW_BUDGET, MARGIN, forward_lower, mark_upper, reverse_upper,
)


SCALE = 10**12
TOL = Q(1, 100000)


def down(x):
    return Q(floor(SCALE * x), SCALE)


@cache
def log_ratio_lower(lo, hi):
    z = (hi-lo)/(hi+lo)
    return down(2*sum(z**j/j for j in range(1, 24, 2)))


@cache
def hit_lower(lo, hi):
    if lo >= hi:
        return Q(0)
    # The full band can be shortened to any stated logarithmic length.
    lam = log_ratio_lower(lo, hi)
    best = Q(0)
    for j in range(1, 7):
        x = min(lam, Q(j))
        best = max(best, 2*x/(j+1)-x*x/(j*(j+1)))
    for order in (4, 6, 8, 10):
        top = min(hi, (RADIUS-Q('.00001'))/(order-1))
        if top <= lo:
            continue
        limit = log_ratio_lower(lo, top)
        for x in {limit, min(limit, Q(3, 2)), min(limit, Q(2)), min(limit, Q(3))}:
            value = sum((-1)**(j+1)*x**j/factorial(j) for j in range(1, order+1))
            best = max(best, value)
    assert best <= 1
    return down(best)


@cache
def cut(n_lo, n_hi):
    increment = Q(0)
    for layer in range(1, 100):
        radius = RADIUS+Q(layer, 4000)
        theta = 2*radius+Q('.00001')
        lo = max(3*theta-1-n_lo, n_hi-1+theta, radius-RADIUS)+MARGIN
        hi = (4-7*theta)/5-MARGIN
        if lo >= hi:
            break
        assert 2*radius+LOW_BUDGET < theta
        assert 7*theta+5*hi < 4-10*EPSILON
        assert 3*theta-1-lo+EPSILON < n_lo <= n_hi < 1-theta+lo-EPSILON
        assert lo > radius-RADIUS and 2*hi < RADIUS
        increment += hit_lower(lo, hi)/4000
    return down(increment/(RADIUS+increment))


@cache
def pair_rate(grid, start):
    low, high = Q(start, grid), Q(start+2, grid)
    return max(cut(low, high), cut(1-high, 1-low))


def saving(eta, mark_end, count, grid):
    # The last coordinate is determined by the sum of exponents being one.
    start, mark = ceil(grid*eta), ceil(grid*mark_end)
    credited = ticks = 0

    def visit(prefix, remaining):
        nonlocal credited, ticks
        order = len(prefix)
        if order == count-1:
            if prefix[-1]+1 > remaining-order:
                return
            if count == 3:
                lower, upper = Q(remaining-2, grid), Q(remaining, grid)
                rate = max(cut(lower, upper), cut(1-upper, 1-lower))
            else:
                rate = max(pair_rate(grid, i+j) for i,j in combinations(prefix, 2))
            if rate:
                weight = Q(1, 2) if Q(prefix[0], grid) < mark_end else Q(1)
                mass = Q(grid, remaining*prod(i+1 for i in prefix))
                ticks += floor(SCALE*mass*weight*rate)
                credited += 1
            return
        first = start if not prefix else max(prefix[-1]+1, mark)
        for j in range(first, remaining//(count-order)+1):
            visit((*prefix,j), remaining-j)

    visit((), grid)
    return Q(ticks, SCALE), credited


def certificate(eta, mark_end, cap):
    assert eta+4*mark_end > 1 and mark_end < cap < Q(1, 2)
    bands = [(eta, mark_end, Q(1, 2)), (mark_end, Q(1), Q(0))]
    ordinary = (1-TOL)*forward_lower(eta, LEVEL)-(1+TOL)*(
        mark_upper(eta, LEVEL, eta, mark_end)/2
        + sum(reverse_upper(eta, bands, j) for j in (3, 4)))
    three, n3 = saving(eta, mark_end, 3, 2000)
    four, n4 = saving(eta, mark_end, 4, 500)
    # log((1-cap)/cap) <= (1-2*cap)/cap, including the entire discarded tail.
    tail = (1+TOL)*(1-2*cap)/cap
    net = ordinary+(1-TOL)*(three+four)-tail
    print(f"eta={eta} g={mark_end} cap={cap} three={n3} four={n4}")
    for name, value in (("ordinary", ordinary), ("saving3", three), ("saving4", four), ("net", net)):
        print(f"{name} floor(10^12 value) = {floor(SCALE*value)}")
    return net


if __name__ == "__main__":
    assert certificate(Q('.173'), Q('.229'), Q('.49999')) > 0
