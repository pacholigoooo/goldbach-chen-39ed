"""Integer enclosures for the three unmarked companion caps (4, 5, 5)."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "astra-central" / "marked-loss-1203" / "weight")]

from CheckChen39ThreeCoordinateTails import upper_rank_masses
from CheckChen39TrueQTripleSol import (
    EULER_UPPER,
    LEVEL,
    adaptive_bad_tail_gain,
    triple_area_lower,
)
from CheckFranzeResidualBase import (
    DENSITY_SCALE,
    KERNEL_SCALE,
    TIGHT_EULER_LO,
    certified_coefficient,
    dickman_enclosure,
    ratio_log_upper,
)


def equal_cutoffs():
    rough = Q(".056")
    inverse_radius = Q(".249975")
    positive_level = 2 * inverse_radius
    assert positive_level == Q(".49995")
    assert LEVEL == Q(".49998")

    positive = certified_coefficient(positive_level, rough, 4000)
    inverse_area = triple_area_lower(inverse_radius, rough, rough, inverse_radius, 18000)
    inverse_rate = EULER_UPPER**3 * rough**3 / inverse_area

    ranks = upper_rank_masses(rough, 8000)
    tail_five = sum(mass for rank, mass in ranks.items() if rank >= 5)
    tail_six = sum(mass for rank, mass in ranks.items() if rank >= 6)
    gain_five = adaptive_bad_tail_gain(rough, rough, rough, 1, rough, 5, inverse_rate, 5)
    gain_six = adaptive_bad_tail_gain(rough, rough, rough, 1, rough, 6, inverse_rate, 5)

    net = positive - inverse_rate * (tail_five + 2 * tail_six) + gain_five + 2 * gain_six
    assert net > Q(".00207994")

    units = 10**12
    for name, value, upper in (
        ("positive lower", positive, False),
        ("inverse rate upper", inverse_rate, True),
        ("rank >= 5 angle upper", tail_five, True),
        ("rank >= 6 angle upper", tail_six, True),
        ("rank >= 5 saving lower", gain_five, False),
        ("rank >= 6 saving lower", gain_six, False),
        ("same-ledger net lower", net, False),
    ):
        scaled = value * units
        outward = scaled.__ceil__() if upper else scaled.__floor__()
        print(name, outward, "/", units)


def mixed_density_boxes(cuts, length, mesh):
    scaled = [(Q(1) / a).__ceil__() for a in cuts]
    rho_lo, rho_hi = dickman_enclosure(mesh, length * max(scaled) + 1)
    lowers = [
        [rho_lo[(Q(j) / a).__ceil__()] for j in range(1, length + 1)] for a in cuts
    ]
    uppers = [
        [rho_hi[(Q(j) / a).__floor__()] for j in range(length)] for a in cuts
    ]
    bound = sum(uppers[0]) * sum(uppers[1]) * sum(uppers[2])
    width = (bound.bit_length() + 7) // 8
    count = length * width
    mask = (1 << (8 * count)) - 1

    def unpack_triple(columns):
        packed = [
            int.from_bytes(b"".join(value.to_bytes(width, "little") for value in row), "little")
            for row in columns
        ]
        product = (packed[0] * packed[1] * packed[2]) & mask
        content = product.to_bytes(count, "little")
        return [int.from_bytes(content[j:j + width], "little") for j in range(0, count, width)]

    return unpack_triple(lowers), unpack_triple(uppers)


def mixed_franze_lower(cuts, level, mesh):
    largest = max(cuts)
    radius = (level - largest) / 2
    offset = Q(".262761") * sum(cuts) / 3
    length = (radius * mesh).__ceil__()
    mass_lo, mass_hi = mixed_density_boxes(cuts, length, mesh)

    numerator = denominator = 0
    for i, (low_mass, high_mass) in enumerate(zip(mass_lo, mass_hi)):
        high = radius - Q(i, mesh)
        low = high - Q(3, mesh)
        denominator += (KERNEL_SCALE * (high + offset)).__ceil__() * high_mass
        if low <= 0:
            continue
        sq_hi = (high + offset)**2
        lower = (low + offset)**2 - sum(min(high, cutoff)**2 for cutoff in cuts) / 2
        lower -= sq_hi * sum(ratio_log_upper(cutoff / low) for cutoff in cuts if low < cutoff)
        mass = low_mass if lower >= 0 else high_mass
        numerator += (KERNEL_SCALE * lower).__floor__() * mass

    width = Q(4, mesh)
    assert width < min(cuts)
    edge = radius**2 / 2 * (
        width**3 / 2
        + 3 * (width + offset)**2 * width * (1 + ratio_log_upper(largest / width))
    )
    units = KERNEL_SCALE * (DENSITY_SCALE * mesh)**3
    signed_lower = Q(numerator, units) - edge
    normalizer = Q(denominator, units)
    assert signed_lower > 0 and normalizer > 0
    return TIGHT_EULER_LO**3 * cuts[0] * cuts[1] * cuts[2] * signed_lower / normalizer**2


def mixed_cutoffs(paired, single, caps, use_prefix, largest, pair_largest):
    pair_cap, single_cap = caps
    cuts = (paired, paired, single)
    radius = Q(".249975")
    positive = mixed_franze_lower(cuts, 2 * radius, 48000)
    scale = EULER_UPPER**3 * paired**2 * single
    rate_pair = scale / triple_area_lower(radius, paired, single, radius, 18000)
    rate_single = scale / triple_area_lower(radius, paired, paired, radius, 18000)
    tail_pair = sum(m for k, m in upper_rank_masses(paired, 8000).items() if k > pair_cap)
    tail_single = sum(m for k, m in upper_rank_masses(single, 8000).items() if k > single_cap)
    charge_pair = rate_pair * tail_pair
    charge_single = rate_single * tail_single
    net = positive - 2 * charge_pair - charge_single
    gain_pair = gain_single = Q(0)
    if use_prefix:
        gain_pair = adaptive_bad_tail_gain(paired, single, paired, 1, paired, pair_cap + 1, rate_pair, 5)
        gain_single = adaptive_bad_tail_gain(paired, paired, paired, 1, single, single_cap + 1, rate_single, 5)
        net += 2 * gain_pair + gain_single
    shape_single = Q(0)
    pair_shapes = [Q(0), Q(0)]
    if largest is not None or pair_largest is not None:
        from CheckChen39CenterShapeSol import smooth_strip_mass

        if largest is not None:
            assert single < largest < 1
            shape_single = rate_single * smooth_strip_mass(largest, 20000, single, 2, single_cap)
        if pair_largest is not None:
            thresholds = pair_largest * 2 if len(pair_largest) == 1 else pair_largest
            assert all(paired < cutoff < 1 for cutoff in thresholds)
            pair_shapes = [rate_pair * smooth_strip_mass(cutoff, 20000, paired, 2, pair_cap)
                           for cutoff in thresholds]
        net -= sum(pair_shapes) + shape_single
    units = 10**12
    print("cutoffs", *cuts, "caps", pair_cap, pair_cap, single_cap)
    print("positive lower", (positive * units).__floor__(), "/", units)
    print("paired axis upper, each", (charge_pair * units).__ceil__(), "/", units)
    print("single axis upper", (charge_single * units).__ceil__(), "/", units)
    print("paired saving lower, each", (gain_pair * units).__floor__(), "/", units)
    print("single saving lower", (gain_single * units).__floor__(), "/", units)
    print("paired largest-prime debit upper", [(charge * units).__ceil__() for charge in pair_shapes], "/", units)
    print("single largest-prime debit upper", (shape_single * units).__ceil__(), "/", units)
    print("same-ledger net lower", (net * units).__floor__(), "/", units)
    configuration = (paired, single, tuple(caps), use_prefix, largest, pair_largest)
    if configuration == (Q(".052"), Q(".073"), (5, 4), False, None, None):
        assert net > Q(".01")
    if configuration == (Q(".052"), Q(".073"), (5, 4), True, Q(".319"), None):
        assert net > Q(".001")
    if configuration == (Q(".076"), Q(".024"), (4, 7), True, None, [Q(".282"), Q(".334")]):
        assert net > Q(".0008")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mixed", type=Q, nargs=2, metavar=("PAIRED", "SINGLE"))
    parser.add_argument("--caps", type=int, nargs=2, default=(5, 4), metavar=("PAIRED", "SINGLE"))
    parser.add_argument("--prefix", action="store_true")
    parser.add_argument("--largest", type=Q)
    parser.add_argument("--pair-largest", type=Q, nargs="+", metavar="CUTOFF")
    args = parser.parse_args()
    if args.mixed is None:
        if args.prefix or args.largest is not None or args.pair_largest is not None or args.caps != (5, 4):
            parser.error("rank and shape overrides require --mixed")
        equal_cutoffs()
    else:
        if args.pair_largest is not None and len(args.pair_largest) not in (1, 2):
            parser.error("--pair-largest needs one shared cutoff or two individual cutoffs")
        mixed_cutoffs(*args.mixed, args.caps, args.prefix, args.largest, args.pair_largest)
