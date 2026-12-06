"""Rational comparison of inverse, prefix and marked-prefix costs on the true high tail."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial

import numpy as np

from Chen39SharedCenterCapCertificate import D, R, prefix_certificate as prefix, print_bound
from Chen39SharedCenterCapCertificate import product_cdf_with_one_companion
from Chen39CompanionInverseCertificate import companion_tails
from Chen39P9ShortFactorCertificate import A, C
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, log_interval


UNITS = prefix.UNITS
GRID = prefix.GRID
Y = Q(".302")
C_INDEX = int(C * GRID)
D_INDEX = (D * GRID).__floor__()
RATE = Q(".083541653318")
DEFAULT_COLORS = ((A, Q(1, 2)), (Y, Q(1, 2)))
WU_BASE = Q(".072")
WU_TARGET = Q(".010")
WU_COLORS = tuple((Q(b), Q(1, 4)) for b in (".072", ".116", ".256", ".32483"))


def ceil_div(numerator, denominator):
    return -((-numerator) // denominator)


def packed_masses(masses, width):
    return int.from_bytes(b"".join(mass.to_bytes(width, "little") for mass in masses), "little")


def prefix_coefficients(first, stop, count, step, fourth_cut=None):
    """Angular masses for tagged prefixes, optionally requiring their fourth label above a cut."""
    cells = [prefix.logmass(x, min(x + step, stop)) for x in range(first, stop, step)]
    if not cells:
        return []
    width = (sum(cells).bit_length() * count + 7) // 8
    if fourth_cut is None:
        coefficients = packed_masses(cells, width)**count
    else:
        low = [mass if min(first + (i + 1) * step, stop) <= fourth_cut else 0
               for i, mass in enumerate(cells)]
        high = [mass if first + i * step >= fourth_cut else 0 for i, mass in enumerate(cells)]
        lower, higher = packed_masses(low, width), packed_masses(high, width)
        # The fixed final label is above the cut. At most three of the other labels may be below it.
        coefficients = sum(comb(count, j) * lower**j * higher**(count - j)
                           for j in range(min(3, count) + 1))
    length = count * (len(cells) - 1) + 1
    raw = coefficients.to_bytes(width * length, "little")
    return [int.from_bytes(raw[i:i + width], "little") for i in range(0, len(raw), width)]


@cache
def upper_log(lo, hi):
    return (UNITS * log_interval(Q(hi, lo), terms=6)[1]).__ceil__()


def forward_rate(lower_y, upper_y, probability_step, base=A, target=C, colors=DEFAULT_COLORS):
    rows = []
    for cutoff, weight in colors:
        probability = product_cdf_with_one_companion((cutoff * GRID).__ceil__(), upper_y, 0, probability_step)
        numerator = (target * GRID).__ceil__() * (base * GRID).__ceil__() * weight.numerator * UNITS**2
        denominator = lower_y * (cutoff * GRID).__floor__() * weight.denominator
        rows.append((probability, numerator, denominator))

    @cache
    def at_radius(radius):
        answer = 0
        for probability, numerator, denominator in rows:
            mass = int(probability[min(radius, len(probability) - 1)])
            if not mass:
                return None
            answer += ceil_div(numerator, denominator * mass)
        return answer

    def rate(residual_level):
        radius = residual_level // (2 * probability_step) - 3
        return None if radius < 0 else at_radius(radius)

    return rate


def inverse_rate(base, target, colors):
    density, _ = dickman_lower()
    result = Q(0)
    for cutoff, weight in colors:
        if cutoff >= R:
            area = R**2 / 2
        else:
            area = Q(0)
            for index in range(1, (R / cutoff * RHO_MESH).__ceil__() + 1):
                lo = Q(index - 1, RHO_MESH) * cutoff
                hi = min(Q(index, RHO_MESH) * cutoff, R)
                area += (hi - lo) * (R - (lo + hi) / 2) * Q(int(density[index]), OUTPUT_SCALE)
        result += weight * TIGHT_EULER_HI**2 * base * target / area
    return Q((result * 10**12).__ceil__(), 10**12)


def inverse_angular_upper(target, order=10, grid=8000):
    """Upper sum of all angular layers of rank at least 'order' by Buchstab recursion."""
    scale = 10**12
    length = (grid / target).__ceil__() + 1
    previous = np.zeros(length, dtype=np.int64)
    previous[grid:2 * grid + 1] = scale
    for start in range(2 * grid + 1, length, grid):
        stop = min(start + grid, length)
        denominators = np.arange(start, stop, dtype=np.int64) - grid - 1
        numerators = previous[start - grid:stop - grid]
        previous[start:stop] = previous[start - 1] + ((numerators + denominators - 1) // denominators).cumsum()
    denominators = np.arange(2 * grid + 1, length, dtype=np.int64) - grid - 1
    for _ in range(2, order + 1):
        bound = np.zeros(length, dtype=np.int64)
        numerators = previous[grid + 1:length - grid]
        bound[2 * grid + 1:] = ((numerators + denominators - 1) // denominators).cumsum()
        previous = bound
    return Q(int(previous[-1]), scale)


def marked_rate(rate, prefix_lo, prefix_hi, last_lo, order, cutoff, step):
    # sum_{extra factor x} (1-x/cutoff)_+ >= order-(1-prefix_lo)/cutoff.
    denominator = order * cutoff - GRID + prefix_lo
    if denominator <= 0:
        return None
    numerator = 0
    for lo in range(last_lo, cutoff, step):
        hi = min(lo + step, cutoff)
        upper = rate(D_INDEX - prefix_hi - hi)
        if upper is None:
            return None
        numerator += upper * upper_log(lo, hi) * (cutoff - lo)
    return ceil_div(numerator, UNITS * denominator)


def gain(k, fourth_cut=None, below=False, mark=False):
    assert not below or k == 4
    assert k >= 4
    order = 10 - k
    angular_step, y_step, probability_step, mark_step = 2, 4, 3, 25
    back = prefix.residual_tail(order, GRID // C_INDEX + 2)
    reverse_rate = (RATE * UNITS).__floor__()
    total = 0
    y_first = C_INDEX + y_step
    y_stop = 1400
    if fourth_cut is not None:
        if below:
            y_stop = min(y_stop, fourth_cut)
        else:
            y_first = max(y_first, fourth_cut)
    for y_lo in range(y_first, y_stop, y_step):
        y_hi = min(y_lo + y_step, y_stop)
        angles = prefix_coefficients(C_INDEX, y_lo, k - 1, angular_step,
                                     fourth_cut if not below else None)
        rates = forward_rate(y_lo, y_hi, probability_step)
        accumulated = 0
        for degree, angular_mass in enumerate(angles):
            if not angular_mass:
                continue
            S_lo = y_lo + (k - 1) * C_INDEX + degree * angular_step
            S_hi = y_hi + (k - 1) * (C_INDEX + angular_step) + degree * angular_step
            if S_hi + order * y_hi >= GRID:
                continue
            old_reverse = reverse_rate * back[(GRID - S_hi) * prefix.BUCH // y_hi] * GRID
            old_reverse //= (GRID - S_lo) * UNITS
            old_forward = rates(D_INDEX - S_hi)
            candidates = [old_forward] if old_forward is not None else []
            if mark:
                for cutoff in (3200, 3450, 3650, 3850):
                    value = marked_rate(rates, S_lo, S_hi, y_lo, order, cutoff, mark_step)
                    if value is not None:
                        candidates.append(value)
            if candidates:
                accumulated += angular_mass * max(0, old_reverse - min(candidates))
        total += accumulated * prefix.logmass(y_lo, y_hi)
    return Q(total, UNITS**(k + 1) * factorial(k - 1))


def adaptive_gain(grid_step, base=A, target=C, colors=DEFAULT_COLORS, minimum_rank=10,
                  override_inverse=None, extra_forward=None):
    """Stop on each actual prefix box or integrate the gain over its next smallest label."""
    target_index = int(target * GRID)
    assert Q(target_index, GRID) == target and target_index % grid_step == 0
    sums = np.arange(0, D_INDEX, grid_step, dtype=np.int64)
    labels = np.arange(target_index, 1400, grid_step, dtype=np.int64)
    label_as_sum_index = labels // grid_step
    label_indexes = np.arange(len(labels))
    log_masses = np.array([prefix.logmass(int(lo), int(lo + grid_step)) for lo in labels], dtype=np.int64)
    weights = (log_masses, log_masses * log_masses // (2 * UNITS))
    unavailable = 10**16
    forward = np.empty((len(sums), len(labels)), dtype=np.int64)
    for j, lo in enumerate(labels.tolist()):
        rates = forward_rate(lo, lo, 3, base, target, colors)
        new_rates = extra_forward(lo) if extra_forward is not None else None
        for i, s in enumerate(sums.tolist()):
            level = D_INDEX - s
            old = rates(level) or unavailable
            new = new_rates(level) if new_rates is not None else None
            forward[i, j] = min(old, new) if new is not None else old

    previous = []
    exact_rate = inverse_rate(base, target, colors) if override_inverse is None else override_inverse
    print_bound("common inverse rate", exact_rate, upward=True)
    old_tail = exact_rate * companion_tails(target, Q(1, 4000), 40)[minimum_rank]
    new_tail = exact_rate * inverse_angular_upper(target, minimum_rank)
    print_bound(f"Buchstab upper for the full rank-at-least-{minimum_rank} inverse tail", new_tail, upward=True)
    print_bound("improvement on the previous full inverse upper", old_tail - new_tail)
    ratio = (exact_rate * UNITS).__floor__()
    upper_sums = sums + grid_step
    shifted_forward = np.vstack((forward[1:], np.full((1, len(labels)), unavailable, dtype=np.int64)))
    for order in range(2, minimum_rank + 1):
        angles = prefix.residual_tail(order, GRID // target_index + 2)
        weighted = np.array([ratio * radius // UNITS for radius in angles], dtype=np.int64)
        index = (GRID - upper_sums)[:, None] * prefix.BUCH // labels[None, :]
        reverse = weighted[index] * GRID // (GRID - sums)[:, None]
        current = np.maximum(0, reverse - shifted_forward)
        current[upper_sums[:, None] + order * labels[None, :] >= GRID] = 0

        for i, upper_sum in enumerate(upper_sums.tolist()):
            continued = np.zeros(len(labels), dtype=np.int64)
            for count, next_gain in enumerate(reversed(previous), start=1):
                finish_at = min((GRID - upper_sum) // order - grid_step,
                                int(sums[-1] - sums[i]) // count - grid_step,
                                int(labels[-2]))
                stop = int(np.searchsorted(labels, finish_at, side="right"))
                if stop == 0:
                    continue
                child_sums = i + count * label_as_sum_index[:stop]
                child_cutoff = label_indexes[:stop] + 1
                # Take every possible sum cell and require the rest above the occupied cell.
                continuation = next_gain[child_sums, child_cutoff]
                for offset in range(1, count + 1):
                    continuation = np.minimum(continuation, next_gain[child_sums + offset, child_cutoff])
                # Distinct branches count exactly one or exactly two labels in this cell.
                contribution = continuation * weights[count - 1][:stop] // UNITS
                continued[:stop] += np.cumsum(contribution[::-1])[::-1]
            current[i] = np.maximum(current[i], continued)
        previous = (previous + [current])[-2:]

    return Q(int(previous[-1][0, 0]), UNITS)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--split", type=Q, default=Q(".0155"))
    parser.add_argument("--order", type=int, default=6)
    parser.add_argument("--adaptive", type=int)
    parser.add_argument("--rank", type=int, default=10)
    parser.add_argument("--wu", action="store_true")
    args = parser.parse_args()
    if args.adaptive:
        parameters = (WU_BASE, WU_TARGET, WU_COLORS) if args.wu else (A, C, DEFAULT_COLORS)
        print_bound("adaptive actual prefix gain", adaptive_gain(args.adaptive, *parameters, args.rank))
    else:
        split = int(args.split * GRID)
        assert Q(split, GRID) == args.split
        old = gain(args.order)
        initial = gain(4, fourth_cut=split, below=True, mark=True)
        final = gain(args.order, fourth_cut=split)
        print_bound("unpartitioned old gain", old)
        print_bound("first four with short fourth and additional weighted tag", initial)
        print_bound("old gain on the actual complementary fourth-factor range", final)
        print_bound("new disjoint gain", initial + final)
        print_bound("net difference", initial + final - old)
