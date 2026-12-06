"""Outward two-color Chen-switch bounds in the fixed-five right window."""

import argparse
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "astra-central" / "evening-1202"))

import MixedHybridCertificate as hybrid_certificate
import OrderedCompanionCertificate as prefix_certificate
from FactorableSwitch import LOW, positive_level
from MixedBuchstabCertificate import INF, INIT, UNIT, initial, linear_table, selberg, up
from Chen39CompanionInverseCertificate import companion_tails
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, TIGHT_EULER_LO, log_interval

D = Q(".49998")
R = D / 2
PRECISION = 10**12


def certify_with_one_companion(c, grid, level_top, y_top, keep, other_c):
    """Specialize the existing mixed Buchstab recurrence to an empty third color."""
    assert other_c == 0
    companion = int(c * grid)
    assert Q(companion, grid) == c
    first = min(companion, min(keep))
    levels = np.arange(int(level_top * grid) + 1, dtype=np.int64)

    upper, lower = initial(levels, first, companion, False, 0)
    upper = np.minimum(upper, selberg(levels, first, first, companion, 0))
    if first in keep:
        keep[first] = (upper.copy(), lower.copy())
    for lo in range(first, int(y_top * grid)):
        hi = lo + 1
        upper_cell, lower_cell = initial(levels, hi, companion, False, 0)
        upper_cell = np.minimum(upper_cell, selberg(levels, lo, hi, companion, 0))
        upper_end, lower_end = upper_cell.copy(), lower_cell.copy()
        for start in range(hi, len(levels), hi):
            end = min(start + hi, len(levels))
            parent = slice(start, end)
            child = slice(start - hi, end - hi)
            new_upper = np.where(
                upper[parent] < INF,
                np.minimum(INF, upper[parent] + up(upper[parent] - lower_cell[child], lo)),
                INF,
            )
            new_lower = np.where(
                upper_cell[child] < INF,
                np.maximum(0, lower[parent] + (lower[parent] - upper_cell[child]) // lo),
                0,
            )
            upper_cell[parent] = np.minimum(
                upper_cell[parent], np.maximum(upper[parent], new_upper)
            )
            lower_cell[parent] = np.maximum(
                lower_cell[parent], np.minimum(lower[parent], new_lower)
            )
            upper_end[parent] = np.minimum(upper_end[parent], new_upper)
            lower_end[parent] = np.maximum(lower_end[parent], new_lower)
        upper = np.minimum.accumulate(upper_end)
        lower = np.maximum.accumulate(lower_end)
        if hi in keep:
            keep[hi] = (upper.copy(), lower.copy())
    assert upper.min() >= UNIT and lower.max() <= UNIT
    return upper, lower


def main_color_budget(a, c, cutoff, bins, grid, *, other_c=Q(0)):
    if other_c:
        upper, base = hybrid_certificate.hybrid((c + other_c) / 2, a, grid, (c, other_c))
    else:
        original = hybrid_certificate.certify
        hybrid_certificate.certify = certify_with_one_companion
        try:
            upper, base = hybrid_certificate.hybrid(c / 2, a, grid, (c, Q(0)))
        finally:
            hybrid_certificate.certify = original

    assert a < cutoff < Q(1, 3) and 4 * cutoff > 1 and a + 4 * cutoff > 1
    marked = one_low = zero_low = 0
    step = (cutoff - a) / bins
    for i in range(bins):
        lo, hi = a + i * step, a + (i + 1) * step
        marked += (PRECISION * upper(D - hi) * log_interval(hi / lo, terms=6)[1] / 2).__ceil__()
        one_low += (PRECISION * step * log_interval((1 - lo - cutoff) / cutoff)[1]
                    / (lo * (1 - lo))).__ceil__()
    step = (Q(1, 3) - cutoff) / bins
    for i in range(bins):
        lo = cutoff + i * step
        zero_low += (PRECISION * step * log_interval((1 - 2 * lo) / lo)[1]
                     / (lo * (1 - lo))).__ceil__()

    coefficient = TIGHT_EULER_HI * a / (D - 2 * (c + other_c))
    debit = Q(marked, PRECISION)
    four_space = max(Q(0), 1 - a - 3 * cutoff)
    four_primes = four_space**3 / (36 * a * cutoff**3)
    switched = coefficient * (Q(one_low + 2 * zero_low, PRECISION) + four_primes)
    return base, debit, switched


def reverse_scale(a, c, other, level):
    assert other == 0 and level == D
    weak = TIGHT_EULER_HI * c / (R - a)
    strong = 2 * TIGHT_EULER_HI**2 * a * c / R**2
    return weak + strong


@cache
def product_cdf_with_one_companion(A, Y, C, step):
    assert C == 0
    x, y = (prefix_certificate.dickman_cells(t, step) for t in (A, Y))
    return np.cumsum(np.convolve(x, y) // prefix_certificate.UNITS)


def ordered_prefix_gain(a, c, cutoff, cap, k):
    # An empty color of unit mass at zero leaves the old "three cells"
    # endpoint loss conservative even though only two factors remain.
    floor_cutoff = Q((cutoff * prefix_certificate.GRID).__floor__(), prefix_certificate.GRID)
    multiplier = prefix_certificate.tail_multiplier
    cdf = prefix_certificate.product_cdf
    prefix_certificate.tail_multiplier = reverse_scale
    prefix_certificate.product_cdf = product_cdf_with_one_companion
    try:
        gain = prefix_certificate.gain(a, c, floor_cutoff, cap, k, other_c=Q(0))
    finally:
        prefix_certificate.tail_multiplier = multiplier
        prefix_certificate.product_cdf = cdf
    # The shared certificate reports twice the gain for one switched companion.
    return gain / 2


def triple_saving(a, c, cutoff, bins=2048):
    """Extra factorable Type II saving on the actual one- and zero-mark triples."""
    _, F = linear_table()
    old = 2 * TIGHT_EULER_LO * a / (D - 2 * c)

    def better(nlo, nhi):
        result = positive_level(nlo, nhi)
        if result is None:
            return Q(0)
        level, tag = result
        candidates = []
        for i in range(16, 34):
            depth = Q(i, 4)
            main_level = level - c * depth - LOW
            if main_level > tag:
                side_upper = Q(int(F[int(depth * 10000)]), INIT)
                candidates.append(2 * TIGHT_EULER_HI * a * side_upper / main_level)
        return max(Q(0), old - min(candidates, default=old))

    saving = 0
    for start, stop, marked in (
        (Q(1, 3), 1 - a - cutoff, True),
        (Q(1, 3), 1 - 2 * cutoff, False),
    ):
        width = (stop - start) / bins
        for i in range(bins):
            lo, hi = start + i * width, start + (i + 1) * width
            xl = max(a if marked else cutoff, 1 - 2 * lo)
            xh = min(cutoff, 1 - hi - cutoff) if marked else (1 - hi) / 2
            if xh <= xl:
                continue
            gain = better(max(lo, 1 - hi, Q(1, 2)), max(hi, 1 - lo))
            log_mass = log_interval(xh * (1 - lo - xl) / (xl * (1 - lo - xh)))[0]
            mass = width * log_mass / (hi * (1 - lo))
            saving += (PRECISION * gain * mass / (2 if marked else 1)).__floor__()
    return Q(saving, PRECISION)


def print_bound(name, value, *, upward=False):
    scaled = PRECISION * value
    integer = scaled.__ceil__() if upward else scaled.__floor__()
    print(name, integer, "/ 10^12", float(value), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a", type=Q, default=Q(".094"))
    parser.add_argument("--c", type=Q, default=Q(".008"))
    parser.add_argument("--cap", type=int, nargs="+", default=[9, 10, 11])
    parser.add_argument("--cutoff", type=Q, nargs="+")
    parser.add_argument("--prefix", type=int, nargs="+", default=[])
    parser.add_argument("--type-ii", action="store_true")
    parser.add_argument("--grid", type=int, default=10000)
    parser.add_argument("--bins", type=int, default=2048)
    parser.add_argument("--min-margin", type=Q)
    args = parser.parse_args()

    a, c = args.a, args.c
    tails = companion_tails(c, Q(1, 4000), 40)
    for cutoff in args.cutoff or [(1 - a) / 3]:
        print("cutoff", cutoff, float(cutoff), flush=True)
        base, mark, switched = main_color_budget(a, c, cutoff, args.bins, args.grid)
        saving = triple_saving(a, c, cutoff) if args.type_ii else Q(0)
        print_bound("base lower", base)
        print_bound("half marked upper", mark, upward=True)
        print_bound("three- and four-prime debt upper", switched, upward=True)
        print_bound("extra Type II saving lower", saving)
        subtotal = base - mark - switched + saving
        print_bound("before companion debt", subtotal)
        for cap in args.cap:
            fee = reverse_scale(a, c, 0, D) * tails[cap + 1] / 2
            gains = [ordered_prefix_gain(a, c, cutoff, cap, k)
                     for k in args.prefix if k <= cap]
            for k, gain in zip((k for k in args.prefix if k <= cap), gains):
                print_bound(f"P{cap} order-{k} prefix gain lower", gain)
            margin = subtotal - fee + max(gains, default=Q(0))
            print_bound(f"P{cap} companion debt upper", fee, upward=True)
            print_bound(f"P{cap} net lower", margin)
            if args.min_margin is not None:
                assert margin > args.min_margin


if __name__ == "__main__":
    main()
