"""Exact inner boxes for the two marked families in the 39ed divisor shell."""

from fractions import Fraction
from itertools import product


def count_boxes(scale=8000, precision=10**12, *, tight=False):
    """Return certified volumes in units of 1/precision, with outward rounding."""
    assert scale % 100 == 0
    singles = doubles = single_lower = double_lower = smooth_upper = 0
    first_cells = range(12 * scale // 100, (scale - 1) // 3)
    first_logs = {j: log_lower(j + 1, j, precision) for j in first_cells} if tight else {}
    for target in range(2 * scale // 5, 9 * scale // 20):
        # log(3t) >= 2(3t-1)/(3t+1) on the whole t cell.
        denominator = scale * (3 * target + scale)
        numerator = 3 * (scale - target) * precision
        if tight:
            # Trapezoidal upper bound for the convex integrand 1-log(3t).
            denominator = 2 * scale
            numerator = 2 * precision - log_lower(3 * target, scale, precision)
            numerator -= log_lower(3 * (target + 1), scale, precision)
        smooth_upper += (numerator + denominator - 1) // denominator
        width_min = scale - 2 * (target + 1)
        width_max = scale - 2 * target
        for first in first_cells:
            residual_max = target + 1 - first
            residual_min = target - first - 1
            log_den = scale * (2 * first + 1)
            if 0 < residual_min and residual_max < min(width_min, first):
                singles += 1
                single_lower += first_logs[first] // scale if tight else 2 * precision // log_den
            elif residual_min > width_max:
                # b endpoints are integers in units of 1/(4*scale).
                low = max(2 * residual_max, 4 * (residual_max - width_min), 0) + 1
                high = min(4 * first, 2 * (residual_min + width_min), 4 * residual_min) - 1
                if low >= high:
                    continue
                # Test the worst corner for each inequality defining the box.
                assert 2 * low > 4 * residual_max
                assert 4 * residual_max - low < 4 * width_min
                assert 2 * high - 4 * residual_min < 4 * width_min
                assert high < 4 * min(first, residual_min)
                doubles += 1
                if tight:
                    double_lower += first_logs[first] * log_lower(high, low, precision) // (scale * precision)
                else:
                    double_lower += 4 * (high - low) * precision // (log_den * (high + low))
    return singles, doubles, single_lower, double_lower, smooth_upper


def log_lower(high, low, unit):
    """Round down six positive terms of log(high/low) at integer precision."""
    assert high >= low > 0
    power = unit * (high - low) // (high + low)
    square = power * power // unit
    total = 0
    for order in range(6):
        total += 2 * power // (2 * order + 1)
        power = power * square // unit
    return total


def check_far_band():
    """Bound the largest subset-sum gap at all corners, in units of 1/10000."""
    factors = [(2490, 2500), (1215, 1220), (610, 614), (310, 314), (142, 145)]
    worst_gap = 0
    for total, *tags in product((4850, 4900), *factors):
        residual = total - sum(tags)
        assert 0 < residual < min(tags)
        partial = max_gap = residual
        for tag in reversed(tags):
            assert partial < tag
            max_gap = max(max_gap, tag - partial)
            partial += tag
        assert partial == total
        assert max_gap < 10000 - 2 * total
        worst_gap = max(worst_gap, max_gap)
        sums = {0}
        for val in (residual, *tags):
            sums = sums.union(s + val for s in sums)
        ordered = sorted(sums)
        assert max(y - x for x, y in zip(ordered, ordered[1:])) == max_gap
    return worst_gap


if __name__ == "__main__":
    singles, doubles, single_lower, double_lower, smooth_upper = count_boxes()
    assert (singles, doubles) == (188505, 405118)
    ratio = Fraction(single_lower + double_lower, smooth_upper)
    assert ratio > Fraction(59, 100)
    print(f"one tag: {singles} boxes, lower {single_lower}/10^12")
    print(f"two tags: {doubles} boxes, lower {double_lower}/10^12")
    print(f"smooth denominator upper {smooth_upper}/10^12; ratio >= {ratio}")
    singles2, doubles2, lo1, lo2, upper = count_boxes(precision=10**15, tight=True)
    assert (singles2, doubles2) == (singles, doubles)
    assert (lo1, lo2, upper) == (10325168643481, 12408648283054, 37881556476844)
    assert 10000 * (lo1 + lo2) > 6001 * upper
    print(f"same boxes, tighter ratio >= {lo1+lo2}/{upper} > 60.01%")
    print(f"far-band maximum subset-sum gap: {check_far_band()}/10000")
