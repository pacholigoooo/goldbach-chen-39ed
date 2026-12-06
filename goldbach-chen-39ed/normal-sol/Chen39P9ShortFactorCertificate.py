"""Certified inverse charges on the actual ten-prime angular layer."""

import argparse
from array import array
from fractions import Fraction as Q
from math import factorial

from Chen39SharedCenterCapCertificate import ordered_prefix_gain, print_bound
from Chen39TrueLowerEndpointCertificate import debit_coefficient, smooth_cap_mass
from Chen39CompanionInverseCertificate import ratio_log_upper


A, C, MARK_LIMIT = Q(".094"), Q(".008"), Q(".302")
P10_MARGIN = Q(".005803996534")
UNITS = 10**12


def exact_layer_tables(rank, mesh, limit, keep_from=None):
    """Upper endpoint enclosures for B_j(u) with exactly j primes."""
    length = (mesh * limit).__ceil__() + 1
    previous = array("Q", [0]) * mesh + array("Q", [UNITS]) * (length - mesh)
    first = rank - 1 if keep_from is None else keep_from
    tables = {1: previous} if first <= 1 else {}
    for j in range(2, rank + 1):
        current = array("Q", [0]) * length
        for i in range(2 * mesh + 1, length):
            denominator = i - mesh - 1
            increment = -(-previous[i - mesh] // denominator)
            current[i] = current[i - 1] + increment
        if j >= first:
            tables[j] = current
        previous = current
    return tables


def bad_layer(tables, mesh, first, sum_two=None, second=None):
    """Bound the rank-ten mass without the required one- and two-prime peel."""
    assert C < first < Q(1, 10)
    assert second is None or first < second < Q(1, 2)
    assert sum_two is None or 2 * first < sum_two < 1
    whole = Q(tables[10][(mesh / first).__ceil__()], UNITS)
    if sum_two is None and second is None:
        return whole

    marked = 0
    step = Q(1, 20000)
    lo = C
    while lo < first:
        hi = min(first, lo + step)
        # If y is the second smallest exponent, failure implies
        # y > min(second, sum_two - x). On this entire cell retain only
        # the smaller uniform lower bound for all nine remaining factors.
        cutoff = max(lo, min(second or 1, (sum_two - hi) if sum_two else 1))
        index = (mesh * (1 - lo) / cutoff).__ceil__()
        debit = ratio_log_upper(hi / lo) * tables[9][index] / (1 - hi)
        marked += debit.__ceil__()
        lo = hi
    return whole + Q(marked, UNITS)


def third_factor_debit(tables, mesh, first, second, sum_two, third, sum_three=None):
    """Charge a high third factor only where the first two tests pass."""
    total = 0
    step = Q(1, 10000)
    x_lo = C
    while x_lo < first:
        x_hi = min(x_lo + step, first)
        y_lo = x_lo
        y_stop = min(second, sum_two - x_lo)
        x_mass = ratio_log_upper(x_hi / x_lo)
        while y_lo < y_stop:
            y_hi = min(y_lo + step, y_stop)
            cutoff = max(y_lo, min(third, (sum_three - x_hi - y_hi) if sum_three else 1))
            scale = 1 - x_lo - y_lo
            index = (mesh * scale / cutoff).__ceil__()
            mass = x_mass * ratio_log_upper(y_hi / y_lo) / (1 - x_hi - y_hi)
            total += (mass * tables[8][index]).__ceil__()
            y_lo = y_hi
        x_lo = x_hi
    return Q(total, UNITS)


def band_density_upper(c, mesh=1000):
    """Maximal union-bound density for proper divisors of rank >=10."""
    max_rank = 32
    tables = exact_layer_tables(max_rank - 1, mesh, 1 / c, keep_from=1)
    cell = Q(1, 2000)
    maximum = Q(0)
    lo = c
    while lo < 1 - c:
        hi = min(lo + cell, 1 - c)
        left = (mesh * hi / c).__ceil__()
        right = (mesh * (1 - lo) / c).__ceil__()
        mass = sum(tables[r][left] * tables[s][right]
                   for r in range(1, max_rank) for s in range(max(1, 10 - r), max_rank + 1 - r))
        denominator = min(lo * (1 - lo), hi * (1 - hi))
        maximum = max(maximum, Q(mass, UNITS**2) / denominator)
        lo = hi

    # For r+s>max_rank, the product bound is the exponential series for
    # log(t(1-t)/c^2), and 1/[t(1-t)] <= 1/[c(1-c)].
    log_max = ratio_log_upper(1 / (4 * c**2))
    tail = log_max**(max_rank - 1) / (factorial(max_rank - 1) * (1 - log_max / max_rank))
    return maximum + tail / (c * (1 - c))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=Q, default=Q(".014"))
    parser.add_argument("--sum-two", type=Q, nargs="*", default=[])
    parser.add_argument("--second", type=Q)
    parser.add_argument("--third", type=Q)
    parser.add_argument("--sum-three", type=Q)
    parser.add_argument("--largest", type=Q)
    parser.add_argument("--prefix", type=int, default=8)
    parser.add_argument("--mesh", type=int, default=4000)
    parser.add_argument("--min-margin", type=Q)
    parser.add_argument("--band-density-c", type=Q)
    args = parser.parse_args()
    if args.band_density_c:
        c = args.band_density_c
        density = band_density_upper(c)
        print_bound("proper-divisor angular density upper", density, upward=True)
        print_bound("inverse fee per unit forbidden exponent", density * debit_coefficient(A, c, Q(0)),
                    upward=True)
        return

    multiplier = debit_coefficient(A, C, Q(0))
    gain = ordered_prefix_gain(A, C, MARK_LIMIT, 10, args.prefix) if args.prefix else Q(0)
    print_bound("existing rank>=11 debit improvement", gain)
    balance = P10_MARGIN + gain
    print_bound("before rank-ten or smooth debit", balance)
    if args.largest:
        cost = multiplier * smooth_cap_mass(C, args.largest, 10, Q(1, 4000))
        print_bound("largest-factor debit upper", cost, upward=True)
        balance -= cost
    tables = exact_layer_tables(10, args.mesh, 1 / C, keep_from=8 if args.third else None)
    for sum_two in args.sum_two or [None]:
        cost = multiplier * bad_layer(tables, args.mesh, args.first, sum_two, args.second)
        print_bound(f"rank-ten outside shortest factor(s), first={args.first}, second={args.second}, sum={sum_two}",
                    cost, upward=True)
        margin = balance - cost
        if args.third:
            assert args.second and sum_two
            cost = multiplier * third_factor_debit(
                tables, args.mesh, args.first, args.second, sum_two, args.third, args.sum_three,
            )
            print_bound("rank-ten additional third-factor debit", cost, upward=True)
            margin -= cost
        print_bound("net lower", margin)
        if args.min_margin is not None:
            assert margin > args.min_margin


if __name__ == "__main__":
    main()
