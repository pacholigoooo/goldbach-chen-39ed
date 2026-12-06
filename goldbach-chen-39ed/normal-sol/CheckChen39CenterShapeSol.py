"""Certified coprime-prime angular debits within the real rank-ten layer."""

import argparse
from fractions import Fraction
from functools import cache
from math import comb, factorial

import numpy as np

from Chen39P9ShortFactorCertificate import A, C
from Chen39SharedCenterCapCertificate import (
    D, R, certify_with_one_companion, hybrid_certificate, prefix_certificate,
    print_bound, product_cdf_with_one_companion,
)
from Chen39TrueLowerEndpointCertificate import debit_coefficient, ratio_log_upper, smooth_cap_mass
from Chen39CompanionInverseCertificate import companion_tails
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, log_interval
from MixedBuchstabCertificate import INIT, MESH, linear_table


RANK = 10
STEP = 4000
LAYER_STEP = 8000
UNITS = 10**12
ORIGINAL_BALANCE = Fraction(".005803996534")
PREFIX_GAIN = Fraction(".002185241678")
TYPE_II_GAIN = Fraction(".000766637984")
BALANCE = ORIGINAL_BALANCE + PREFIX_GAIN + TYPE_II_GAIN


@cache
def angular_layers():
    """Integer upper bounds for exact-rank B_j with the given sieve cutoff."""
    length = (LAYER_STEP / C).__ceil__() + 2
    previous = np.zeros(length, dtype=np.int64)
    previous[LAYER_STEP:] = UNITS
    index = np.arange(2 * LAYER_STEP + 1, length)
    denominator = index - LAYER_STEP - 1
    layers = {1: previous}
    for rank in range(2, RANK + 1):
        current = np.zeros_like(previous)
        numerator = previous[index - LAYER_STEP]
        current[index] = ((numerator + denominator - 1) // denominator).cumsum()
        layers[rank] = current
        previous = current
    return layers


@cache
def cell_mass(index):
    return (UNITS * ratio_log_upper(Fraction(index + 1, index))).__ceil__()


def sums_of_logs(begin, end, count):
    """Return exact integer polynomial coefficients of the upper log masses."""
    if not count:
        return [1]
    if begin >= end:
        return []
    cells = [cell_mass(index) for index in range(begin, end)]
    width = (sum(cells).bit_length() * count + 7) // 8
    packed = int.from_bytes(b"".join(x.to_bytes(width, "little") for x in cells), "little")
    length = count * (len(cells) - 1) + 1
    values = (packed**count).to_bytes(length * width, "little")
    return [int.from_bytes(values[i:i + width], "little") for i in range(0, len(values), width)]


def residual_mass(rank, total_lo, total_hi, cutoff):
    if STEP - total_lo < rank * cutoff:
        return 0
    remaining_floor = STEP - total_hi
    assert remaining_floor > 0
    upper_index = (LAYER_STEP * (STEP - total_lo) + cutoff - 1) // cutoff
    bound = int(angular_layers()[rank][upper_index])
    return (bound * STEP + remaining_floor - 1) // remaining_floor


def few_factors(limit, required):
    """Upper bound exact-rank shapes with fewer than 'required' factors below limit."""
    first = int(C * STEP)
    stop = int(limit * STEP)
    assert Fraction(first, STEP) == C and Fraction(stop, STEP) == limit
    result = Fraction(0)
    for small_count in range(required):
        numerator = 0
        for degree, weight in enumerate(sums_of_logs(first, stop, small_count)):
            low = small_count * first + degree
            high = low + small_count
            numerator += weight * residual_mass(RANK - small_count, low, high, stop)
        result += Fraction(numerator, UNITS**(small_count + 1) * factorial(small_count))
    return result


def low_small_factor_mass(limit, cutoff_sum):
    """Upper bound shapes with too little exponent mass below the cutoff."""
    first = int(C * STEP)
    stop = int(limit * STEP)
    assert Fraction(stop, STEP) == limit
    result = Fraction(0)
    for small_count in range((cutoff_sum / C).__floor__() + 1):
        numerator = 0
        for degree, weight in enumerate(sums_of_logs(first, stop, small_count)):
            low = small_count * first + degree
            if low > cutoff_sum * STEP:
                break
            numerator += weight * residual_mass(RANK - small_count, low, low + small_count, stop)
        result += Fraction(numerator, UNITS**(small_count + 1) * factorial(small_count))
    return result


def large_prefix_sum(count, limit):
    """Upper bound exact-rank shapes whose 'count' smallest exponents sum too high."""
    first = int(C * STEP)
    cutoff_sum = int(limit * STEP)
    assert Fraction(first, STEP) == C and Fraction(cutoff_sum, STEP) == limit
    numerator = 0
    for largest in range(first, STEP // (RANK - count + 1) + 1):
        # Open the inner labels to the end of the largest label's cell.
        total_weight = 0
        for degree, weight in enumerate(sums_of_logs(first, largest + 1, count - 1)):
            low = largest + (count - 1) * first + degree
            high = low + count
            if high >= cutoff_sum:
                total_weight += weight * residual_mass(RANK - count, low, high, largest)
        numerator += cell_mass(largest) * total_weight
    return Fraction(numerator, UNITS**(count + 1) * factorial(count - 1))


def rank_ten_maximum_above(cut):
    """Upper bound a rank-ten maximum above a cutoff greater than 1/2."""
    start = int(cut * STEP)
    assert Fraction(start, STEP) == cut > Fraction(1, 2)
    numerator = sum(cell_mass(index) * residual_mass(9, index, index + 1, int(C * STEP))
                    for index in range(start, (STEP * (1 - 9 * C)).__ceil__()))
    return Fraction(numerator, UNITS**2)


def three_large_obstruction(cut):
    """Upper bound the obstruction with three large and seven small factors."""
    small_limit = 1 - 2 * cut
    simplex_width = (3 * cut - 1) / 2 - 7 * C
    denominator = factorial(9) * factorial(7) * factorial(3) * C**7 * (small_limit + 7 * C)**3
    return 4 * simplex_width**9 / denominator


def narrow_split_fees(cut):
    """Upper bounds from gaps in six labels and the two four-label obstructions."""
    gap = 1 - 2 * cut
    gap_failure = sum(few_factors(gap + (count - 1) * C, count) for count in range(1, 7))
    first = int(C * STEP)
    star_limit = (3 * cut - 1) / 2
    upper_cell = (STEP * (star_limit - 6 * C)).__ceil__()
    star_numerator = 0
    for degree, weight in enumerate(sums_of_logs(first, upper_cell, 7)):
        lower_sum = Fraction(7 * first + degree, STEP)
        if lower_sum >= star_limit:
            break
        rate = (3 * cut - 1 - 2 * lower_sum)**2 / (2 * (gap + lower_sum)**3)
        star_numerator += weight * (rate * UNITS).__ceil__()
    star = Fraction(star_numerator, UNITS**8 * factorial(7) * factorial(3))

    triangle_width = (5 * cut - 2) / 3 - 6 * C
    smallest_last = (2 - 3 * cut + 6 * C) / 2
    triangle = (27 * triangle_width**9
                / (12 * factorial(9) * factorial(6) * C**6 * smallest_last * (gap + 6 * C)**3))
    return gap_failure, star, triangle


def signed_rebate():
    """Lower bound the rebate from a genuine bad t and two marks of v."""
    companion_limit = Fraction(".0945")
    center_limit = Fraction(".0085")
    companion_budget = Fraction(".1943")
    center_budget = Fraction(".0400")
    assert 2 * companion_limit + 9 * center_limit + companion_budget + center_budget < Fraction(".49998")
    lower, upper = linear_table()
    companion_index = (MESH * companion_budget / A).__floor__()
    center_index = (MESH * center_budget / center_limit).__floor__()
    companion_lower = Fraction(int(lower[companion_index]), INIT)
    companion_upper = Fraction(int(upper[companion_index]), INIT)
    center_gap = Fraction(int(upper[center_index] - lower[center_index]), INIT)
    positive_coefficient = companion_lower - companion_upper * center_gap
    center_mass = log_interval(center_limit / C)[0]**9 / factorial(9)
    companion_mass = log_interval(companion_limit / A)[0]**2 / 2
    return positive_coefficient * C / center_limit * center_mass * companion_mass / 90


def exact_reverse_coefficient():
    rho, _ = dickman_lower()
    area = Fraction(0)
    for index in range(1, (R / A * RHO_MESH).__ceil__() + 1):
        lo = Fraction(index - 1, RHO_MESH) * A
        hi = min(Fraction(index, RHO_MESH) * A, R)
        area += (hi - lo) * (R - (lo + hi) / 2) * Fraction(int(rho[index]), OUTPUT_SCALE)
    print_bound("weak Selberg area lower", area)
    return TIGHT_EULER_HI**2 * A * C * (1 / (2 * area) + 1 / R**2)


def uniform_sum_cdf(order, point):
    """CDF numerator, denominator order!, for uniforms on [0, 1]."""
    return sum((-1)**j * comb(order, j) * max(point - j, 0)**order for j in range(order + 1))


def smooth_strip_mass(cap, grid=20000, cutoff=C, min_rank=2, max_rank=RANK, lower=False):
    """Bound a smooth angular cutoff with fractional boundary boxes."""
    low = int(cutoff * grid)
    stop = int(cap * grid)
    assert Fraction(low, grid) == cutoff and Fraction(stop, grid) == cap
    if lower:
        masses = [(UNITS * log_interval(Fraction(x + 1, x), terms=6)[0]).__floor__()
                  for x in range(low, stop)]
        cell_ratio = Fraction(low, low + 1)
    else:
        masses = [(UNITS * ratio_log_upper(Fraction(x + 1, x))).__ceil__()
                  for x in range(low, stop)]
        cell_ratio = Fraction(low + 1, low)
    width = (sum(masses).bit_length() * (max_rank - 1) + 7) // 8
    polynomial = int.from_bytes(b"".join(mass.to_bytes(width, "little") for mass in masses), "little")
    product = 1
    answer = Fraction(0)
    for order in range(1, max_rank):
        product *= polynomial
        if order + 1 < min_rank:
            continue
        count = order * (len(masses) - 1) + 1
        strip_lo = grid - stop - order * low
        strip_hi = grid - low - order * low
        first = max(0, strip_lo - order + 1)
        last = min(count - 1, strip_hi - 1)
        if first > last:
            continue
        data = product.to_bytes(count * width, "little")
        total = Fraction(0)
        density_ratio = cell_ratio**order
        for index in range(first, last + 1):
            weight = int.from_bytes(data[index * width:(index + 1) * width], "little")
            if strip_lo <= index and index + order <= strip_hi:
                total += weight
            else:
                volume = uniform_sum_cdf(order, strip_hi - index) - uniform_sum_cdf(order, strip_lo - index)
                total += weight * min(1, density_ratio * Fraction(volume, factorial(order)))
        answer += total / (UNITS**order * factorial(order))
    return answer


def simultaneous_shape_fee(maximum, short, mesh=20000):
    """Charge rank-ten no-short points outside the maximum-prime debit once only."""
    smaller_maximum = smooth_strip_mass(maximum, mesh)
    all_no_short = Fraction(int(angular_layers()[RANK][(LAYER_STEP / short).__ceil__()]), UNITS)
    overlap = smooth_strip_mass(maximum, mesh, cutoff=short, min_rank=RANK, lower=True)
    return smaller_maximum + all_no_short - overlap


def certify_adaptive_shapes():
    from CheckChen39OrderedMarkSol import inverse_angular_upper

    multiplier = Fraction(".083541653318")
    inverse = multiplier * inverse_angular_upper(C, RANK + 1)
    # Reproduce the lower savings with CheckChen39OrderedMarkSol.py --adaptive 1 --rank 11.
    available = Fraction(".021884113848") + TYPE_II_GAIN - inverse + Fraction(".002436314")
    largest = Fraction(".22945")
    short = Fraction(".01277")
    no_short = Fraction(int(angular_layers()[RANK][(LAYER_STEP / short).__ceil__()]), UNITS)
    margin = available - multiplier * smooth_strip_mass(largest)
    print_bound("adaptive balance with maximum above .22945", margin)
    assert margin > Fraction(".000004850902")
    margin = available - multiplier * no_short
    print_bound("adaptive balance with a .01277 short prime at rank ten", margin)
    assert margin > Fraction(".000024148756")

    for maximum, short, claimed in (
        (".19", ".013", ".0000956275"),
        (".21", ".014", ".0000259359"),
        (".22", ".016", ".0001392919"),
        (".2225", ".017", ".0001238056"),
    ):
        margin = available - multiplier * simultaneous_shape_fee(Fraction(maximum), Fraction(short))
        print_bound(f"adaptive balance with maximum above {maximum} and short prime within {short}", margin)
        assert margin > Fraction(claimed)


def certify_tighter_maximum():
    multiplier = exact_reverse_coefficient()
    print_bound("exact-area inverse coefficient upper", multiplier, upward=True)
    # Set the same rounded-up coefficient for both the full reverse term and its replacement savings.
    multiplier = Fraction((multiplier * UNITS).__ceil__(), UNITS)
    assert multiplier <= Fraction(".083541653318")
    prefix = prefix_certificate
    original_rate, original_cdf = prefix.tail_multiplier, prefix.product_cdf
    prefix.tail_multiplier = lambda a, c, other, level: 2 * multiplier
    prefix.product_cdf = product_cdf_with_one_companion
    try:
        gain = prefix.gain(A, C, Fraction(".302"), RANK, 8, other_c=Fraction(0)) / 2
    finally:
        prefix.tail_multiplier, prefix.product_cdf = original_rate, original_cdf
    print_bound("eight-prefix gain at the tighter reverse rate", gain)
    inverse = multiplier * companion_tails(C, Fraction(1, 4000), 40)[RANK + 1]
    print_bound("tighter full inverse fee", inverse, upward=True)
    first_balance = Fraction(".021884113848") + TYPE_II_GAIN
    cap = Fraction(".22865")
    smooth = multiplier * smooth_cap_mass(C, cap, RANK, Fraction(1, 16000))
    print_bound("tighter smooth fee", smooth, upward=True)
    margin = first_balance - inverse + gain - smooth
    print_bound(f"net with maximum above {cap}", margin)
    assert margin > Fraction(".000016189")
    available = first_balance - inverse + gain
    for short in (Fraction(".01291"), Fraction(".013")):
        index = (LAYER_STEP / short).__ceil__()
        bad = multiplier * Fraction(int(angular_layers()[RANK][index]), UNITS)
        extra = multiplier * smooth_cap_mass(C, Fraction(".18"), RANK, Fraction(1, 8000)) if short == Fraction(".013") else 0
        print_bound(f"rank ten with no factor below X^{short}, fee", bad, upward=True)
        print_bound(f"net after retaining the short factor {short}", available - bad - extra)
        assert available > bad + extra

    from CheckChen39OrderedMarkSol import inverse_angular_upper
    sharper_inverse = multiplier * inverse_angular_upper(C, RANK + 1)
    print_bound("direct angular inverse fee", sharper_inverse, upward=True)
    for cap in (Fraction(".2288"), Fraction(".22885"), Fraction(".2289"), Fraction(".22895"), Fraction(".229")):
        smooth = multiplier * smooth_strip_mass(cap)
        sharp_margin = first_balance - sharper_inverse + gain - smooth
        print_bound(f"net with direct inverse and fractional strip, max above {cap}", sharp_margin)
        if cap == Fraction(".22885"):
            assert sharp_margin > Fraction(".000022325627")
    short = Fraction(".01288")
    index = (LAYER_STEP / short).__ceil__()
    bad = multiplier * Fraction(int(angular_layers()[RANK][index]), UNITS)
    short_margin = first_balance - sharper_inverse + gain - bad
    print_bound("net keeping a .01288 actual short factor at rank ten", short_margin)
    assert short_margin > Fraction(".000023200987")


def check_zheng_tag_budget(side, primary):
    """Check the powers for putting one actual label of size at most X^.302 in a slot."""
    other_slot = Fraction(".305")
    smooth_slot = primary - other_slot
    total = side + primary
    assert total < Fraction(11, 18)
    assert max(4 * total - smooth_slot - 1,
               Fraction(7, 4) * total - smooth_slot / 4,
               Fraction(3, 2) * total + smooth_slot / 2) < Fraction(11, 12)
    assert other_slot > Fraction(".302")

    slack = Fraction(".00025")
    for block in (Fraction(7, 18), Fraction(1, 2), primary - Fraction(".003") + slack):
        smooth_slot = min(block - slack, primary - Fraction(".003"))
        other_slot = primary - smooth_slot
        assert smooth_slot > Fraction(".302") and smooth_slot < block
        assert Fraction(".49999") - side - other_slot > 4 * side + other_slot
        assert Fraction(2, 3) * primary < block and primary + block < 1
        assert (22 * side + 17 * other_slot + 5 * smooth_slot) / 9 + block < Fraction(8, 9)
        assert (40 * side + 34 * other_slot + 10 * smooth_slot) / 19 + block < Fraction(16, 19)
        assert other_slot + Fraction(3, 2) * (side + block) < 1


def certify_zheng_mark():
    """Compare the numerical fees under the stated tagged two-residue prime input."""
    budgets = [(Fraction(".032"), Fraction(".4894")), (Fraction(".035"), Fraction(".4859"))]
    for side, primary in budgets:
        check_zheng_tag_budget(side, primary)
    _, upper_f = linear_table()

    def linear_upper(depth):
        if depth <= 3:
            return 2 * TIGHT_EULER_HI / depth
        return Fraction(int(upper_f[(depth * MESH).__floor__()]), INIT)

    original = hybrid_certificate.certify
    hybrid_certificate.certify = certify_with_one_companion
    try:
        previous, _ = hybrid_certificate.hybrid(C / 2, A, 10000, (C, Fraction(0)))
    finally:
        hybrid_certificate.certify = original
    savings = Fraction(0)
    longer_label_savings = Fraction(0)
    boxes = 2048
    step = (Fraction(".302") - A) / boxes
    for i in range(boxes):
        lo = A + i * step
        hi = lo + step
        bound = min(linear_upper(side / C) * linear_upper((primary - hi) / A)
                    for side, primary in budgets)
        gain = max(0, previous(D - hi) - bound) * log_interval(hi / lo, terms=6)[0] / 2
        savings += gain
        if lo >= Fraction(".245"):
            longer_label_savings += gain
    print_bound("conditional two-slot total marked savings", savings)
    print_bound("conditional two-slot savings for labels above .245", longer_label_savings)
    assert savings > Fraction(".004596068564")
    assert longer_label_savings > Fraction(".002004785519")


def certify():
    multiplier = debit_coefficient(A, C, Fraction(0))
    for height in (Fraction(".2283"), Fraction(".22")):
        fee = multiplier * smooth_cap_mass(C, height, RANK, Fraction(1, 4000))
        print_bound(f"largest above {height}, smooth fee", fee, upward=True)
        print_bound("margin before extra shape fees", BALANCE - fee)
        assert BALANCE > fee
    print("Using largest cutoff .22", flush=True)
    shape = [(Fraction(".020"), 1), (Fraction(".040"), 2), (Fraction(".060"), 3),
             (Fraction(".080"), 4), (Fraction(".105"), 5), (Fraction(".125"), 6)]
    shape_fees = Fraction(0)
    for limit, required in shape:
        fee = multiplier * few_factors(limit, required)
        shape_fees += fee
        print_bound(f"factor {required} above {limit}", fee, upward=True)
    remaining = BALANCE - multiplier * smooth_cap_mass(C, Fraction(".22"), RANK, Fraction(1, 4000))
    print_bound("margin with all individual cutoffs", remaining - shape_fees)
    prefix_fee = multiplier * large_prefix_sum(6, Fraction(".370"))
    print_bound("six-factor product above X^.370", prefix_fee, upward=True)
    print_bound("margin including the product cutoff", remaining - shape_fees - prefix_fee)
    assert remaining > shape_fees + prefix_fee
    for cut, lower_maximum in ((Fraction(".401"), Fraction(".22")),
                               (Fraction(".4005"), Fraction(".222"))):
        high = multiplier * rank_ten_maximum_above(1 - cut)
        triadic = multiplier * three_large_obstruction(cut)
        low = multiplier * smooth_cap_mass(C, lower_maximum, RANK, Fraction(1, 4000))
        print_bound(f"balanced factor at {cut}, high maximum fee", high, upward=True)
        print_bound("three large obstruction fee", triadic, upward=True)
        print_bound(f"net with balance and maximum above {lower_maximum}", BALANCE - high - triadic - low)
        assert BALANCE > high + triadic + low
    for cut, lower_maximum in ((Fraction(".45"), Fraction(".215")),
                               (Fraction(".46"), Fraction(".21"))):
        high = multiplier * rank_ten_maximum_above(1 - cut)
        shape_costs = tuple(multiplier * fee for fee in narrow_split_fees(cut))
        low = multiplier * smooth_cap_mass(C, lower_maximum, RANK, Fraction(1, 4000))
        for label, fee in zip(("large maximum", "six-label gaps", "star", "triangle"), (high,) + shape_costs):
            print_bound(f"narrow interval at {cut}, {label} fee", fee, upward=True)
        net = BALANCE - high - sum(shape_costs) - low
        print_bound(f"narrow balance with maximum above {lower_maximum}", net)
        assert net > 0
    off_center_maximum = Fraction(".22525")
    off_center_high = multiplier * rank_ten_maximum_above(Fraction(".65"))
    off_center_low = multiplier * smooth_cap_mass(C, off_center_maximum, RANK, Fraction(1, 4000))
    off_center_thin = multiplier * low_small_factor_mass(Fraction(".125"), Fraction(".044"))
    print_bound("small-factor mass at most .044", off_center_thin, upward=True)
    print_bound("rank-ten maximum above .65", off_center_high, upward=True)
    print_bound("off-center balance with a large maximum", BALANCE - off_center_high - off_center_low - off_center_thin)
    assert BALANCE > off_center_high + off_center_low + off_center_thin
    assert signed_rebate() > Fraction(4, 10**25)
    print("signed rebate above 4 / 10^25", flush=True)
    return remaining - shape_fees


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--exact-area", action="store_true")
    choice.add_argument("--adaptive-shapes", action="store_true")
    choice.add_argument("--zheng-mark", action="store_true")
    args = parser.parse_args()
    if args.exact_area:
        certify_tighter_maximum()
    elif args.adaptive_shapes:
        certify_adaptive_shapes()
    elif args.zheng_mark:
        certify_zheng_mark()
    else:
        certify()

