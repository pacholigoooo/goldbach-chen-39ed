"""Outward rational certificates for segmented prime-factor markers."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import ceil, comb, factorial, floor, prod


SCALE = 10**14
GRID = 6000
ROUNDOFF = Q(1, 10000)


def log_bounds(value):
    if value < 1:
        lower, upper = log_bounds(1 / value)
        return -upper, -lower
    argument = (value - 1) / (value + 1)
    square = argument * argument
    term = argument
    total = Q(0)
    for j in range(32):
        total += Q(2, 2 * j + 1) * term
        term *= square
    error = 2 * term / (65 * (1 - square))
    return Q(floor(SCALE * total), SCALE), Q(ceil(SCALE * (total + error)), SCALE)


def partitions(left, right, pieces=1600):
    width = (right - left) / pieces
    for i in range(pieces):
        yield left + i * width, left + (i + 1) * width


def forward_lower(eta, level):
    top = level / eta - 1
    assert 1 < top <= 5
    total = log_bounds(top)[0]
    if top <= 3:
        return total
    correction = 0
    for left, right in partitions(Q(3), top):
        lower = log_bounds(left - 2)[0] * log_bounds(top / right)[0] / (right - 1)
        correction += floor(SCALE * (right - left) * lower)
    return total + Q(correction, SCALE)


def mark_upper(eta, level, left, right):
    assert eta <= left < right < level

    def mark_primitive(stop):
        return stop * (level - left) / (left * (level - stop))

    total = log_bounds(mark_primitive(right))[1]
    top = (level - left) / eta
    assert top <= 5
    if top <= 3:
        return total
    correction = 0
    for lpoint, rpoint in partitions(Q(3), top):
        effective_end = min(right, level - eta * lpoint)
        upper = log_bounds(rpoint - 2)[1] * log_bounds(mark_primitive(effective_end))[1]
        correction += ceil(SCALE * (rpoint - lpoint) * upper / (lpoint - 1))
    return total + Q(correction, SCALE)


def stencil_volume(k, r):
    numerator = sum((-1)**j * comb(k, j) * (r - j)**(k - 1) for j in range(r + 1))
    return Q(numerator, factorial(k - 1))


def reciprocal_blocks(k, r, start, target, bands, width):
    """Pack nonnegative polynomial coefficients in a base larger than every product coefficient."""
    for left, right, _ in bands:
        lo = max(0, int(GRID * left) - start)
        hi = min(target - r + 1, int(GRID * right) - start)
        encoded = bytearray(max(0, hi) * width)
        for n in range(lo, hi):
            denominator = k * (start + n) + r
            numerator = SCALE * GRID * k
            reciprocal = (numerator + denominator - 1) // denominator
            encoded[n * width:(n + 1) * width] = reciprocal.to_bytes(width, "little")
        yield int.from_bytes(encoded, "little")


def reverse_upper(eta, bands, k):
    """Bound the positive remainder over the k-factor simplex."""
    assert all((x * GRID).denominator == 1 for band in bands for x in band[:2])
    start = int(GRID * eta)
    target = GRID - k * start
    if target <= 0:
        return Q(0)

    max_entry = ceil(SCALE / eta)
    bound = max_entry**k * (target + 1)**(k - 1)
    width = (bound.bit_length() + 7) // 8
    mask = (1 << (8 * width)) - 1
    profiles = []
    for profile in combinations_with_replacement(range(len(bands)), k):
        if not sum(bands[j][0] for j in profile) < 1 < sum(bands[j][1] for j in profile):
            continue
        residual = 1 - sum(bands[j][2] for j in profile)
        if residual > 0:
            symmetry = prod(factorial(count) for count in Counter(profile).values())
            profiles.append((profile, residual / symmetry))

    total = Q(0)
    for r in range(1, min(k, target + 1)):
        blocks = tuple(reciprocal_blocks(k, r, start, target, bands, width))
        shift = 8 * width * (target - r)
        coefficient_sum = sum(
            weight * ((prod(blocks[j] for j in profile) >> shift) & mask)
            for profile, weight in profiles
        )
        total += stencil_volume(k, r) * coefficient_sum

    h_over_eta = 1 / (GRID * eta)
    centroid_error = 1 + Q(k * (k + 1), 2) * h_over_eta**2 * (1 + h_over_eta)**k
    return total * centroid_error / (SCALE**k * GRID**(k - 1))


def check_case(name, eta, level, steps, top, cap, net_floor):
    eta, level = Q(eta), Q(level)
    bands = []
    left = eta
    for right, weight in steps:
        right, weight = Q(right), Q(weight)
        bands.append((left, right, weight))
        left = right
    bands.append((left, Q(1), Q(0)))
    assert bands[0][2] >= Q(1, 2)
    assert eta + top * bands[0][1] > 1
    assert bands[-1][0] < Q(49, 100)

    lower = forward_lower(eta, level)
    mark = sum(weight * mark_upper(eta, level, left, right) for left, right, weight in bands if weight)
    reverse = [reverse_upper(eta, bands, k) for k in range(3, top + 1)]
    high_tail = Q(0) if cap is None else log_bounds((1 - cap) / cap)[1]
    if cap is not None:
        assert bands[-1][0] < cap < Q(1, 2)
    net = (1 - ROUNDOFF) * lower - (1 + ROUNDOFF) * (mark + sum(reverse) + high_tail)
    assert net > Q(net_floor), (name, float(net))

    end = Q(1, 2) if cap is None else cap
    semi_lower = semi_upper = Q(0)
    for left, right, weight in bands:
        right = min(right, end)
        if right > left:
            log_lower, log_upper = log_bounds(right * (1 - left) / (left * (1 - right)))
            semi_lower += (1 - weight) * log_lower
            semi_upper += (1 - weight) * log_upper
    calibration = 1 / (1 + semi_upper + Q(2, 1000))
    calibration_upper = 1 / (1 + semi_lower - Q(2, 1000))
    credit = Q(99, 100) * (2 / level) * net * calibration
    print(
        name, "forward", f"{float(lower):.12f}", "mark", f"{float(mark):.12f}",
        "reverse", [round(float(value), 12) for value in reverse],
        "tail", f"{float(high_tail):.12f}", "net >", f"{float(net):.12f}",
        "calibration >", f"{float(calibration):.12f}",
        "calibration <", f"{float(calibration_upper):.12f}", "credit >", f"{float(credit):.12f}",
    )
    return credit, calibration, calibration_upper


if __name__ == "__main__":
    original_level = ".4999"
    large = [(".312", "1/2")]
    step = [(".24", "1/2"), (".25", "1/3")]
    credit, _, untrimmed_upper = check_case("large", ".095", original_level, large, 3, None, ".09548")
    assert credit > Q(".1498")
    credit, trimmed_lower, _ = check_case(
        "large_trimmed", ".095", original_level, large, 3, Q(".48"), ".01543"
    )
    assert untrimmed_upper < Q(".397") and trimmed_lower > Q(".409") and credit > Q(".025")
    credit, _, _ = check_case("step", ".155", original_level, step, 4, None, ".01377")
    assert credit > Q(".022")
    check_case("step_trimmed", ".155", original_level, step, 4, Q(".498"), ".00577")
    check_case("higher_cut", ".168", original_level, [(".234", "1/2")], 4, None, ".000270")
    check_case("higher_cut_near_half", ".1685", ".49998", [(".234", "1/2")], 4, None, ".000078")
