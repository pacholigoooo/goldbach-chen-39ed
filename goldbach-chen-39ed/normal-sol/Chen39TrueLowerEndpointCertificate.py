"""Outward three-color budgets with a genuinely prime lower endpoint q."""

import argparse
from fractions import Fraction as Q
from math import factorial

from Chen39SharedCenterCapCertificate import (
    R, main_color_budget, prefix_certificate, print_bound,
)
from Chen39CompanionInverseCertificate import companion_tails, ratio_log_upper
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, ceiling_scaled


def debit_coefficient(a, cutoff, remaining):
    """Half ordinary cap a, half the unmarked main color sieved to R."""
    weak = TIGHT_EULER_HI * cutoff / (R - a - remaining)
    strong = 2 * TIGHT_EULER_HI**2 * a * cutoff / (R - remaining)**2
    return (weak + strong) / 2


def ordered_prefix_gain(a, cutoff, remaining, mark_limit, cap, order):
    """Replace the inverse formula on fixed ordered-prefix boxes."""
    original = prefix_certificate.tail_multiplier

    def inverse_coefficient(main, marked, remaining, level):
        assert level == 2 * R
        return 2 * debit_coefficient(main, marked, remaining)

    prefix_certificate.tail_multiplier = inverse_coefficient
    try:
        return prefix_certificate.gain(a, cutoff, mark_limit, cap, order, other_c=remaining) / 2
    finally:
        prefix_certificate.tail_multiplier = original


def smooth_cap_mass(c, limit, cap, step):
    """Upper bound for the angular mass with every factor exponent <= limit."""
    assert 0 < c < limit < 1 and step > 0 and 2 <= cap < 1 / c
    units = 10**12
    grid = []
    lo = c
    while lo < limit:
        hi = min(lo + step, limit)
        grid.append(ceiling_scaled(ratio_log_upper(hi / lo), units))
        lo = hi

    # Symmetry and the sum of the exponents being one let us omit the last
    # denominator, replace j! by (j-1)!, and restrict the sum of free
    # exponents to [1-limit, 1-c]. Include every cell that can meet the band.
    width = ((sum(grid)**(cap - 1)).bit_length() + 8) // 8
    packed = int.from_bytes(b"".join(mass.to_bytes(width, "little") for mass in grid), "little")
    power, total = 1, Q(0)
    for count in range(1, cap):
        first = max(0, ((1 - limit - count * (c + step)) / step).__ceil__())
        last = min(count * (len(grid) - 1), ((1 - (count + 1) * c) / step).__floor__())
        byte_count = width * (last + 1)
        power = (power * packed) & ((1 << (8 * byte_count)) - 1)
        if first <= last:
            blocks = power.to_bytes(byte_count, "little")
            mass = sum(int.from_bytes(blocks[i:i + width], "little")
                       for i in range(width * first, byte_count, width))
            total += Q(mass, units**count * factorial(count))
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a", type=Q, default=Q(".094"))
    parser.add_argument("--c", type=Q, default=Q(".008"))
    parser.add_argument("--b", type=Q, default=Q(0))
    parser.add_argument("--outer-cap", type=int, nargs="+", default=[14, 15, 16])
    parser.add_argument("--largest", type=Q, nargs="+")
    parser.add_argument("--outer-largest", type=Q)
    parser.add_argument("--center-prefix", type=int)
    parser.add_argument("--outer-prefix", type=int)
    parser.add_argument("--min-margin", type=Q)
    args = parser.parse_args()
    a, c, b = args.a, args.c, args.b
    assert 0 < c < a and 0 <= b < a and a + c + b < R
    assert b > 0 or all(x is None for x in (args.center_prefix, args.outer_prefix, args.outer_largest))
    limits = args.largest if args.largest is not None else ([Q(".22")] if not b else [])

    mark_limit = (1 - a) / 3
    baseline, mark, main_tail = main_color_budget(a, c, mark_limit, 2048, 10000, other_c=b)
    multiplier = debit_coefficient(a, c, b)
    center_tail = multiplier * companion_tails(c, Q(1, 4000), 32)[11]
    for title, value, upward in (
        ("base lower", baseline, False),
        ("half-mark upper", mark, True),
        ("main triples upper", main_tail, True),
        ("fixed-six P10 debit upper", center_tail, True),
    ):
        print_bound(title, value, upward=upward)
    balance = baseline - mark - main_tail - center_tail
    if args.center_prefix:
        saving = ordered_prefix_gain(a, c, b, mark_limit, 10, args.center_prefix)
        print_bound("fixed-six ordered-prefix gain lower", saving)
        balance += saving
    print_bound("before outer/smooth debits", balance)

    smooth = [(limit, multiplier * smooth_cap_mass(c, limit, 10, Q(1, 4000)))
              for limit in limits]
    for limit, debit in smooth:
        print_bound(f"all fixed-six factors <= X^{limit}, upper", debit, upward=True)
    if b:
        tails = companion_tails(b, Q(1, 1000), 28)
        outer = [(cap, debit_coefficient(a, b, c) * tails[cap + 1]) for cap in args.outer_cap]
    else:
        outer = [(None, Q(0))]
    for cap, debit in outer:
        if cap:
            print_bound(f"outer P{cap} debit upper", debit, upward=True)
            if args.outer_prefix:
                gain = ordered_prefix_gain(a, b, c, mark_limit, cap, args.outer_prefix)
                print_bound(f"outer P{cap} ordered-prefix gain lower", gain)
                debit -= gain
            if args.outer_largest:
                cost = debit_coefficient(a, b, c) * smooth_cap_mass(
                    b, args.outer_largest, cap, Q(1, 4000),
                )
                print_bound(f"all outer factors <= X^{args.outer_largest}, upper", cost, upward=True)
                debit += cost
        for limit, cost in smooth or [(None, Q(0))]:
            margin = balance - debit - cost
            print_bound(f"P10, outer cap={cap}, largest cutoff={limit}, net lower", margin)
            if args.min_margin is not None:
                assert margin > args.min_margin


if __name__ == "__main__":
    main()
