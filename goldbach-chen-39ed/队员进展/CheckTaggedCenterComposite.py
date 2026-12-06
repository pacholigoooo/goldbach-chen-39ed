"""Exact rational bounds for the second-centre switch with two-prime tags."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import ceil, factorial, floor, prod
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from CheckChen39TaggedCenterCut import (
    EPSILON,
    LEVEL,
    LOW_BUDGET,
    MARGIN,
    RADIUS,
    SCALE,
    TOL,
    forward_lower,
    hit_lower,
    mark_upper,
    reverse_upper,
)


LAYER_STEPS = 4000
USE_CLOSURE = False


@cache
def log_bounds(lo, hi):
    ratio = (hi - lo) / (hi + lo)
    series = 2 * sum(ratio**j / j for j in range(1, 24, 2))
    upper = series + 2 * ratio**25 / (25 * (1 - ratio**2))
    return Q(floor(SCALE * series), SCALE), Q(ceil(SCALE * upper), SCALE)


def clipped_log_lower(start, end, cutoff, full_lower):
    if cutoff >= end:
        return full_lower
    if cutoff <= start:
        return Q(0)
    z = (cutoff - start) / (cutoff + start)
    return Q(floor(SCALE * 2 * (z + z**3/3 + z**5/5)), SCALE)


def no_hit_bound(a_lo, a_hi, b_lo, b_hi, shell_lo, a_start, a_end, b_start, b_end, selected):
    """Lower-bound a disjoint branch having exactly selected B and zero A."""
    even_a = [a_lo**j / factorial(j) for j in range(8)]
    odd_a = [a_hi**j / factorial(j) for j in range(8)]
    even_b = [b_lo**j / factorial(j) for j in range(12)]
    odd_b = [b_hi**j / factorial(j) for j in range(12)]

    partial = best = Q(0)
    for order in range(8):
        if order % 2:
            partial -= sum(odd_a[a] * odd_b[selected + order - a]
                           * (factorial(selected + order - a)
                              // (factorial(selected) * factorial(order - a)))
                           for a in range(order + 1))
            best = max(best, partial)
        else:
            exact_part = sum(even_a[a] * even_b[selected + order - a]
                           * (factorial(selected + order - a)
                              // (factorial(selected) * factorial(order - a)))
                           for a in range(order + 1)
                           if a*a_end + (selected + order - a)*b_end < shell_lo)
            if order:
                top = (shell_lo - selected*b_end - Q(".00000001")) / order
                clipped = (clipped_log_lower(a_start, a_end, top, a_lo)
                           + clipped_log_lower(b_start, b_end, top, b_lo))
                exact_part = max(exact_part, even_b[selected] * clipped**order / factorial(order))
            partial += exact_part
    return best


def unequal_pair_bonus(lo, hi, cut, shell_lo, pair_lo, pair_hi, a_logs, b_logs):
    """Count disjoint pairs in two bands outside B, with zero or one B."""
    best = Q(0)
    shares = (Q(1, 5), Q(1, 4), Q(1, 3))
    if USE_CLOSURE:
        shares += (Q(1, 8), Q(1, 6))
    for share in shares:
        low_start = max(cut, share * lo)
        low_end = min(pair_lo, low_start + (hi - lo) / 2)
        high_start = max(pair_hi, lo - low_start)
        high_end = min(lo, hi - low_end)
        if low_start >= low_end or high_start >= high_end:
            continue
        assert low_end <= pair_lo <= pair_hi <= high_start <= high_end <= lo
        assert low_start + high_start >= lo and low_end + high_end <= hi
        assert high_start >= cut

        low_logs, high_logs = log_bounds(low_start, low_end), log_bounds(high_start, high_end)
        total_hi = a_logs[1] + b_logs[1] + low_logs[1] + high_logs[1]
        credit = Q(0)
        for b_number in (0, 1):
            top = low_end + high_end + b_number * pair_hi
            if top >= shell_lo:
                continue
            base_lo = low_logs[0] * high_logs[0] * b_logs[0]**b_number
            base_hi = low_logs[1] * high_logs[1] * b_logs[1]**b_number
            partial = base_lo - base_hi * total_hi
            new_top = (shell_lo - top - Q(".00000001")) / 2
            clipped = sum(clipped_log_lower(start, end, new_top, logs[0])
                          for start, end, logs in ((lo, hi, a_logs),
                                                  (pair_lo, pair_hi, b_logs),
                                                  (low_start, low_end, low_logs),
                                                  (high_start, high_end, high_logs)))
            lower3 = partial + base_lo * clipped**2 / 2 - base_hi * total_hi**3 / 6
            partial = max(partial, lower3)
            credit += max(Q(0), partial)
        best = max(best, credit)
    return best


@cache
def hit_composite(lo, hi, layer):
    alone = hit_lower(lo, hi)
    shell_lo = RADIUS + Q(layer - 1, LAYER_STEPS)
    shell_hi = RADIUS + Q(layer, LAYER_STEPS)
    atom_minimum = Q(2, LAYER_STEPS) if USE_CLOSURE else shell_hi - RADIUS
    if USE_CLOSURE:
        assert lo > shell_hi - RADIUS + MARGIN + Q(1, LAYER_STEPS)
    pair_lo = max(lo / 2, atom_minimum)
    pair_hi = min(lo, hi / 2)
    if pair_lo >= pair_hi:
        return alone, Q(0)
    assert 2*pair_lo >= lo and 2*pair_hi <= hi and pair_hi <= lo
    assert pair_lo >= atom_minimum
    a_lo, a_hi = log_bounds(lo, hi)
    b_lo, b_hi = log_bounds(pair_lo, pair_hi)

    extra = Q(0)
    for selected in (2, 3, 4):
        extra += no_hit_bound(a_lo, a_hi, b_lo, b_hi, shell_lo, lo, hi, pair_lo, pair_hi, selected)
    extra += unequal_pair_bonus(lo, hi, atom_minimum, shell_lo, pair_lo, pair_hi,
                               (a_lo, a_hi), (b_lo, b_hi))
    extra = max(Q(0), min(extra, 1 - alone))
    return alone, Q(floor(SCALE * extra), SCALE)


@cache
def cut(lo_n, hi_n):
    old_mass = bonus_mass = Q(0)
    for layer in range(1, LAYER_STEPS // 40):
        radius = RADIUS + Q(layer, LAYER_STEPS)
        theta = 2 * radius + Q(".00001")
        lo = max(3 * theta - 1 - lo_n, hi_n - 1 + theta, radius - RADIUS) + MARGIN
        hi = (4 - 7 * theta) / 5 - MARGIN
        if lo >= hi:
            break
        assert 2 * radius + LOW_BUDGET < theta
        assert 7 * theta + 5 * hi < 4 - 10 * EPSILON
        assert 3 * theta - 1 - lo + EPSILON < lo_n <= hi_n < 1 - theta + lo - EPSILON
        assert lo > radius - RADIUS and 2 * hi < RADIUS
        old, bonus = hit_composite(lo, hi, layer)
        old_mass += old / LAYER_STEPS
        bonus_mass += bonus / LAYER_STEPS
    new_mass = old_mass + bonus_mass
    return (floor(SCALE * old_mass / (RADIUS + old_mass)),
            floor(SCALE * new_mass / (RADIUS + new_mass)))


@cache
def pair_rate(grid, start):
    low, high = Q(start, grid), Q(start + 2, grid)
    return tuple(max(x, y) for x, y in zip(cut(low, high), cut(1 - high, 1 - low)))


@cache
def triple_rate(grid, remaining):
    low, high = Q(remaining - 2, grid), Q(remaining, grid)
    return tuple(max(x, y) for x, y in zip(cut(low, high), cut(1 - high, 1 - low)))

def savings(eta, mark_end, count, grid):
    start, mark = ceil(grid * eta), ceil(grid * mark_end)
    ticks = [0, 0]

    def visit(prefix, remaining):
        order = len(prefix)
        if order == count - 1:
            if prefix[-1] + 1 > remaining - order:
                return
            if count == 3:
                rates = triple_rate(grid, remaining)
            else:
                rates = tuple(map(max, zip(*(pair_rate(grid, i + j)
                                            for i, j in combinations(prefix, 2)))))
            if rates[1]:
                denominator = remaining * prod(i + 1 for i in prefix)
                if prefix[0] < mark:
                    denominator *= 2
                for index, rate in enumerate(rates):
                    ticks[index] += grid * rate // denominator
            return
        first = start if not prefix else max(prefix[-1] + 1, mark)
        for j in range(first, remaining // (count - order) + 1):
            visit((*prefix, j), remaining - j)

    visit((), grid)
    return tuple(Q(value, SCALE) for value in ticks)


def certificate(eta, mark_end, three_grid=2000, four_grid=500, cap=Q(".49999")):
    assert eta + 4 * mark_end > 1 and mark_end < cap < Q(1, 2)
    bands = [(eta, mark_end, Q(1, 2)), (mark_end, Q(1), Q(0))]
    ordinary = (1 - TOL) * forward_lower(eta, LEVEL) - (1 + TOL) * (
        mark_upper(eta, LEVEL, eta, mark_end) / 2
        + sum(reverse_upper(eta, bands, j) for j in (3, 4)))
    three = savings(eta, mark_end, 3, three_grid)
    four = savings(eta, mark_end, 4, four_grid)
    tail = (1 + TOL) * (1 - 2 * cap) / cap
    net = [ordinary + (1 - TOL) * (x + y) - tail for x, y in zip(three, four)]
    print(f"eta={eta} g={mark_end} cap={cap} grids={three_grid}/{four_grid}")
    print("floor(10^12 ordinary) =", floor(SCALE * ordinary))
    for index, name in enumerate(("single", "single_and_double")):
        print(f"{name}: saving3={floor(SCALE * three[index])}"
              f" saving4={floor(SCALE * four[index])} net={floor(SCALE * net[index])}")
    return net[1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("eta", type=Q, nargs="?", default=Q(521, 3000))
    parser.add_argument("mark", type=Q, nargs="?", default=Q(".226"))
    parser.add_argument("--cap", type=Q, default=Q(".49999"))
    parser.add_argument("--require-positive", action="store_true")
    parser.add_argument("--three-grid", type=int, default=2000)
    parser.add_argument("--four-grid", type=int, default=500)
    parser.add_argument("--tight-geometry", action="store_true")
    parser.add_argument("--factor-closure", action="store_true")
    parser.add_argument("--layer-steps", type=int, choices=(4000, 8000), default=4000)
    args = parser.parse_args()
    if args.tight_geometry:
        MARGIN = Q(".000003")
        EPSILON = Q(".000001")
    LAYER_STEPS = args.layer_steps
    USE_CLOSURE = args.factor_closure
    net = certificate(args.eta, args.mark, args.three_grid, args.four_grid, args.cap)
    if args.require_positive:
        assert net > 0, net
    if (args.eta, args.mark, args.cap) == (Q(521, 3000), Q(".226"), Q(".49999")):
        assert net > Q(".00004")
