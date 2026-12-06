"""Outward whole-tail and prefix prices for the genuine Chen companion weight."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache

from CheckChen39CenterShapeSol import (
    LAYER_STEP, TYPE_II_GAIN, angular_layers, simultaneous_shape_fee, smooth_strip_mass,
)
from Chen39P9ShortFactorCertificate import UNITS as ANGULAR_UNITS
from CheckChen39OrderedMarkSol import GRID, UNITS, WU_COLORS, adaptive_gain, inverse_angular_upper
from CheckChen39TrueQTripleSol import EULER_UPPER, OUTPUT_SCALE, RHO_MESH, dickman_lower
from Chen39SharedCenterCapCertificate import R, main_color_budget, prefix_certificate, print_bound


STRIP_MASS = Q(".2928932")
BASE = Q(".094")
STOP = Q(".302")
WU_BASE = Q(".072")
WU_SECOND = Q(".116")
WU_MASS = Q(".49999998")


def inverse_price(base, target):
    upper_fraction = (1 - base / R)**2
    strip = min(STRIP_MASS, upper_fraction)
    assert 0 < upper_fraction < 1
    relative_cost = strip**2 / upper_fraction + (1 - strip)**2 / (1 - upper_fraction)
    return EULER_UPPER**2 * base * target * relative_cost / (R**2 / 2)


def wu_inverse_price(target):
    upper_fraction = (1 - WU_BASE / R)**2
    other_tail = ((R - WU_SECOND) / (R - WU_BASE))**2
    strip = min(WU_MASS, upper_fraction)
    assert strip * other_tail < STRIP_MASS
    cost = strip**2 / upper_fraction + (1 - strip)**2 / (1 - upper_fraction)
    return EULER_UPPER**2 * WU_BASE * target * cost / (R**2 / 2)


@cache
def density_envelopes():
    lower, _ = dickman_lower()
    upper = [OUTPUT_SCALE] * len(lower)
    for i in range(RHO_MESH + 1, len(lower)):
        upper[i] = upper[i - 1] - lower[i - RHO_MESH] // i
    return lower, upper


@cache
def mixed_areas(cutoff):
    """Doubled integer areas int_0^R (R-x) rho(x/cutoff) dx."""
    rho_lo, rho_hi = density_envelopes()
    lower, upper = [0], [0]
    so_far_lo = so_far_hi = 0
    for i in range(1, 2 * (R * GRID).__ceil__() + 1):
        numerator = (i - 1) * RHO_MESH
        denominator = 2 * cutoff
        index_hi = numerator // denominator
        index_lo = (i * RHO_MESH + denominator - 1) // denominator
        right = rho_lo[index_lo] if index_lo < len(rho_lo) else 0
        left = rho_hi[min(index_hi, len(rho_hi) - 1)]
        lower.append(lower[-1] + 2 * so_far_lo + right)
        upper.append(upper[-1] + 2 * so_far_hi + left)
        so_far_lo += right
        so_far_hi += left
    return lower, upper


@cache
def third_color_areas(radius, cutoff, mesh=20000):
    """The full and one-axis-shifted simplex areas use one Dickman coordinate."""
    if radius <= 0:
        return Q(0), Q(0)
    rho_lo, rho_hi = density_envelopes()
    low = high = Q(0)
    for i in range((radius * mesh).__ceil__()):
        first, last = Q(i, mesh), min(radius, Q(i + 1, mesh))
        left = (first * RHO_MESH / cutoff).__floor__()
        right = (Q((i + 1) * RHO_MESH, mesh) / cutoff).__ceil__()
        mass = ((radius - first)**3 - (radius - last)**3) / (6 * OUTPUT_SCALE)
        if right < len(rho_lo):
            low += mass * rho_lo[right]
        high += mass * rho_hi[min(left, len(rho_hi) - 1)]
    return low, high


def three_inverse_price(base, target, other):
    full, _ = third_color_areas(R, other)
    inside, above = third_color_areas(R - base, other)
    if above <= STRIP_MASS * full:
        cost = 1 / full
    else:
        cost = STRIP_MASS**2 / inside + (1 - STRIP_MASS)**2 / (full - inside)
    return EULER_UPPER**3 * base * target * other * cost


def three_ordered_gain(base, target, other, cap, order, rate):
    original = prefix_certificate.tail_multiplier
    prefix_certificate.tail_multiplier = lambda *_: 2 * rate
    try:
        return prefix_certificate.gain(base, target, STOP, cap, order, other_c=other) / 2
    finally:
        prefix_certificate.tail_multiplier = original


def three_color_budget(target, other, target_cap, outer_cap, target_order, outer_order):
    positive, tags, triples = main_color_budget(BASE, target, STOP, 2048, 10000, other_c=other)
    head = positive - tags - triples
    balance = head
    print_bound("three-color original Chen margin", head)
    for name, bad, kept, cap, order in (("center", target, other, target_cap, target_order),
                                        ("outer", other, target, outer_cap, outer_order)):
        rate = three_inverse_price(BASE, bad, kept)
        charge = rate * inverse_angular_upper(bad, cap + 1, grid=4000)
        gain = three_ordered_gain(BASE, bad, kept, cap, order, rate) if order else Q(0)
        print_bound(f"{name} constrained inverse rate", rate, upward=True)
        print_bound(f"{name} whole-tail charge", charge, upward=True)
        print_bound(f"{name} common-price prefix saving", gain)
        balance -= charge - gain
    print_bound("three-color net lower", balance)
    return balance


def wu_area_price(lower, upper, level, first, second):
    """Area price with the nested one-half and one-minus-root-half mass bounds."""
    full = lower[level]
    if upper[first] <= WU_MASS * full and upper[second] <= STRIP_MASS * full:
        return 1 / Q(full)
    candidates = []
    if lower[first] and WU_MASS * upper[second] <= STRIP_MASS * lower[first]:
        candidates.append(WU_MASS**2 / lower[first] + (1 - WU_MASS)**2 / (full - lower[first]))
    middle = lower[first] - lower[second]
    middle_high = upper[first] - upper[second]
    if lower[second]:
        outside = full - lower[second]
        if (1 - STRIP_MASS) * middle_high <= (WU_MASS - STRIP_MASS) * outside:
            candidates.append(STRIP_MASS**2 / lower[second] + (1 - STRIP_MASS)**2 / outside)
        if middle and full > lower[first]:
            candidates.append(STRIP_MASS**2 / lower[second] + (WU_MASS - STRIP_MASS)**2 / middle
                              + (1 - WU_MASS)**2 / (full - lower[first]))
    return min(candidates) if candidates else None


def forward_prices(base, target, cutoff, wu=False):
    """When q is already prime, use the same strip constraint on v."""
    lower, upper = mixed_areas(cutoff)
    threshold = 2 * GRID * base
    assert threshold.denominator == 1
    area_units = 2 * (2 * GRID)**2 * OUTPUT_SCALE
    prefactor = EULER_UPPER**2 * base * target * area_units * UNITS

    @cache
    def price(level):
        if level <= 0:
            return None
        full = lower[level]
        if not full:
            return None
        strip_index = max(0, level - threshold.numerator)
        if wu:
            second_index = max(0, level - int(2 * GRID * WU_SECOND))
            cost = wu_area_price(lower, upper, level, strip_index, second_index)
            return (prefactor * cost).__ceil__() if cost is not None else None
        if upper[strip_index] <= STRIP_MASS * full:
            return (prefactor / full).__ceil__()
        upper_strip = lower[strip_index]
        lower_strip = full - upper_strip
        assert upper_strip and lower_strip
        constrained = STRIP_MASS**2 / upper_strip + (1 - STRIP_MASS)**2 / lower_strip
        return (prefactor * constrained).__ceil__()

    return price


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rough", type=Q, default=Q(".008"))
    parser.add_argument("--cap", type=int, default=10)
    parser.add_argument("--largest", type=Q, nargs="+", default=[])
    parser.add_argument("--short", type=Q)
    parser.add_argument("--prefix-step", type=int)
    parser.add_argument("--joint-forward", action="store_true")
    parser.add_argument("--type-ii", action="store_true")
    parser.add_argument("--wu", action="store_true")
    parser.add_argument("--head-lower", type=Q)
    parser.add_argument("--outer", type=Q)
    parser.add_argument("--outer-cap", type=int, default=15)
    parser.add_argument("--center-fixed-prefix", type=int)
    parser.add_argument("--outer-fixed-prefix", type=int)
    parser.add_argument("--min-margin", type=Q)
    args = parser.parse_args()

    c = args.rough
    if args.outer is not None:
        assert not args.wu and not args.type_ii and not args.joint_forward
        margin = three_color_budget(c, args.outer, args.cap, args.outer_cap,
                                    args.center_fixed_prefix, args.outer_fixed_prefix)
        if args.min_margin is not None:
            assert margin > args.min_margin
        return
    base = WU_BASE if args.wu else BASE
    if args.wu:
        subtotal = args.head_lower
    elif c == Q(".008"):
        subtotal = Q(".021884113848")
    else:
        main, marks, triples = main_color_budget(BASE, c, STOP, 2048, 10000)
        subtotal = main - marks - triples
    if args.type_ii:
        assert c == Q(".008") and not args.wu
        subtotal += TYPE_II_GAIN
    charge = wu_inverse_price(c) if args.wu else inverse_price(base, c)
    print_bound("joint inverse rate", charge, upward=True)
    paid = charge * inverse_angular_upper(c, args.cap + 1)
    gain = Q(0)
    if args.prefix_step:
        color_arms = WU_COLORS if args.wu else ((base, Q(1, 2)), (STOP, Q(1, 2)))
        new_forward = None
        if args.joint_forward:
            new_forward = lambda y: forward_prices(base, c, y, args.wu)
        gain = adaptive_gain(args.prefix_step, base, c, color_arms, args.cap + 1,
                             override_inverse=charge, extra_forward=new_forward)
    print_bound("whole bad-rank angle fee", paid, upward=True)
    print_bound("common-weight prefix saving", gain)
    if subtotal is None:
        print_bound("required positive Chen head", paid - gain, upward=True)
        return
    print_bound("original Chen margin before companion", subtotal)
    margin = subtotal - paid + gain
    print_bound("net lower", margin)
    if args.short is not None:
        assert c == Q(".008") and args.cap == 10
        e = (LAYER_STEP / args.short).__ceil__()
        shape = Q(int(angular_layers()[10][e]), ANGULAR_UNITS)
        print_bound("terminal-rank short-factor cutoff, net lower", margin - charge * shape)
        if not args.largest and args.min_margin is not None:
            assert margin - charge * shape > args.min_margin
    for maximum in args.largest:
        if args.short is None:
            shape_fee = charge * smooth_strip_mass(maximum, 20000, c, 2, args.cap)
        else:
            shape_fee = charge * simultaneous_shape_fee(maximum, args.short)
        print_bound(f"largest-prime cutoff {maximum}, net lower", margin - shape_fee)
        if args.min_margin is not None:
            assert margin - shape_fee > args.min_margin
    if not args.largest and args.short is None and args.min_margin is not None:
        assert margin > args.min_margin


if __name__ == "__main__":
    main()
