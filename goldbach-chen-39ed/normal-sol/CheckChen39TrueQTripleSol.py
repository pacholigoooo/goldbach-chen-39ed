"""Rational signed bounds for true q, q+2 in P3, and q+6 in P5."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys
import numpy as np

from CheckRatliffOrdinaryShiftSol import buchstab_tail_upper as raw_buchstab_tail_upper, log_interval

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "tools"))
sys.path.insert(0, str(ROOT / "astra-central" / "evening-1202"))
from MixedBuchstabCertificate import INIT, MESH, linear_table
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower


LEVEL = Q(".49998")
EULER_UPPER = Q(3562144837, 2000000000)
SCALE = 10**12
buchstab_tail_upper = cache(raw_buchstab_tail_upper)


def cells(first, last, mesh):
    if first >= last:
        return
    for i in range((first * mesh).__floor__(), (last * mesh).__ceil__()):
        yield max(first, Q(i, mesh)), min(last, Q(i + 1, mesh))


def vector_lower(left, center, mesh):
    f_table, F_table = linear_table()
    answer = (0, Q(0))
    for k in range(1, (LEVEL * mesh).__floor__()):
        center_level = Q(k, mesh)
        j = (MESH * (LEVEL - center_level) / left).__floor__()
        i = (MESH * center_level / center).__floor__()
        if min(i, j) < 2 * MESH or max(i, j) >= len(f_table):
            continue
        f, F, g, G = int(f_table[j]), int(F_table[j]), int(f_table[i]), int(F_table[i])
        answer = max(answer, (f * G + F * (g - G), center_level))
    return Q(answer[0], INIT**2), answer[1]


@cache
def rho_cells(cut, mesh):
    values, _ = dickman_lower()
    result = []
    for i in range(1, (LEVEL * mesh / 2).__ceil__() + 1):
        index = (Q(i * RHO_MESH, mesh) / cut).__ceil__()
        result.append(values[index] if index < len(values) else 0)
    return result


@cache
def cumulative_rho(cut, mesh):
    running = [0]
    for value in rho_cells(cut, mesh):
        running.append(running[-1] + value)
    return running


def selberg_area_lower(left, right, radius, mesh):
    last = (radius * mesh).__floor__()
    first_rows = rho_cells(left, mesh)
    second_prefix = cumulative_rho(right, mesh)
    mass = sum(first_rows[i - 1] * second_prefix[last - i] for i in range(1, last))
    return Q(mass, (mesh * OUTPUT_SCALE)**2)


def triple_vector_lower(left, center, outer, mesh):
    lower, upper = (row.astype(np.int64) for row in linear_table())
    recipients = np.arange(1, (LEVEL * mesh).__floor__(), dtype=np.int64)
    left_indices = np.array([(MESH * Q(int(i), mesh) / left).__floor__()
                             for i in recipients], dtype=np.int64)
    center_indices = np.array([(MESH * Q(int(i), mesh) / center).__floor__()
                               for i in recipients], dtype=np.int64)
    left_indices = np.minimum(left_indices, len(lower) - 1)
    center_indices = np.minimum(center_indices, len(lower) - 1)
    answer = (0, Q(0), Q(0))
    for outer_level, _ in cells(2 * outer, LEVEL - 2 * (left + center), mesh):
        count = (mesh * (LEVEL - outer_level)).__floor__() - 1
        center_part = recipients[:count]
        left_part = count + 1 - center_part
        i = left_indices[left_part - 1]
        j = center_indices[center_part - 1]
        k = min((MESH * outer_level / outer).__floor__(), len(lower) - 1)
        ok = (i >= 2 * MESH) & (j >= 2 * MESH) & (k >= 2 * MESH)
        if not np.any(ok):
            continue
        i, j = i[ok], j[ok]
        # With all selected depths at least 2, each table entry is at most 2*INIT.
        # Round each product down before the last multiply.
        ut, uv, uw = upper[i], upper[j], int(upper[k])
        lt, lv, lw = lower[i], lower[j], int(lower[k])
        primary = (lt * uv + ut * (lv - uv)) // INIT
        other = (ut * uv + INIT - 1) // INIT
        count_lower = primary * uw + other * (lw - uw)
        index = int(np.argmax(count_lower))
        answer = max(answer, (int(count_lower[index]), Q(int(center_part[ok][index]), mesh),
                              outer_level))
    return Q(answer[0], INIT**2), answer[1:]


TRIPLE_RHO_SCALE = 10**6


@cache
def triple_density_rows(cut, mesh):
    return np.array([row * TRIPLE_RHO_SCALE // OUTPUT_SCALE
                     for row in rho_cells(cut, mesh)], dtype=np.int64)


@cache
def two_density_convolution(first, second, mesh):
    first_rows = triple_density_rows(first, mesh)
    second_rows = triple_density_rows(second, mesh)
    assert len(first_rows) * TRIPLE_RHO_SCALE**2 < 2**63
    return np.convolve(first_rows, second_rows)


@cache
def triple_density_prefix(cut, mesh):
    prefix = [0]
    for row in triple_density_rows(cut, mesh):
        prefix.append(prefix[-1] + int(row))
    return prefix


def triple_area_lower(first, second, third, radius, mesh):
    last = (radius * mesh).__floor__()
    first_two = two_density_convolution(first, second, mesh)
    third_prefix = triple_density_prefix(third, mesh)
    mass = sum(int(first_two[i - 2]) * third_prefix[last - i] for i in range(2, last))
    return Q(mass, (mesh * TRIPLE_RHO_SCALE)**3)


def forward_mark_upper(left, center, mark_stop, angular_mesh, area_mesh):
    total = 0
    for low, high in cells(left, mark_stop, angular_mesh):
        area = selberg_area_lower(left, center, (LEVEL - high) / 2, area_mesh)
        charge = EULER_UPPER**2 * left * center * log_interval(high / low, 6)[1] / area
        total += (charge * SCALE).__ceil__()
    return Q(total, SCALE)


@cache
def actual_v_tail_upper(left, mark_stop, mesh, z_panels=0):
    """The weighted v-rank >=4 angle where fewer than three factors are marked."""
    mass = 0
    for small_factors, x_first, x_last, y_first, y_last in (
        (2, left, mark_stop, left, mark_stop),
        (1, left, mark_stop, mark_stop, Q(1, 3)),
        (0, mark_stop, Q(1, 4), mark_stop, Q(1, 3)),
    ):
        for xlo, xhi in cells(x_first, x_last, mesh):
            for ylo, yhi in cells(y_first, min(y_last, (1 - xlo) / 3), mesh):
                if yhi <= xlo:
                    continue
                beta = max(ylo, mark_stop)
                large = 1 - xlo - ylo
                small = 1 - xhi - yhi
                zhi = large / 2
                if zhi <= beta:
                    continue
                assert zhi < small and large / beta < 4
                # omega(u)=(1+max(0, log(u-1)))/u for 1<=u<=3.
                z_log = rough_remainder_log(beta, zhi, small, large, z_panels)
                charge = (3 - small_factors) * (xhi - xlo) * (yhi - ylo)
                charge *= z_log / (xlo * ylo * small)
                mass += (charge * SCALE).__ceil__()
    return Q(mass, SCALE)


def reciprocal_product_log(lower, upper, total):
    return log_interval(upper * (total - lower) / (lower * (total - upper)), 6)[1]


def rough_remainder_log(lower, upper, total_low, total_high, panels):
    value = reciprocal_product_log(lower, upper, total_low)
    if not panels:
        return value * (1 + max(0, total_high / lower - 3))
    last = min(upper, total_high / 3)
    if lower >= last:
        return value
    width = (last - lower) / panels
    for i in range(panels):
        first = lower + i * width
        log_bound = log_interval(total_high / first - 2, 6)[1]
        value += log_bound * reciprocal_product_log(first, first + width, total_low)
    return value


@cache
def actual_v_tail_order_upper(left, mark_stop, cap, mesh, z_panels):
    if cap == 3:
        return actual_v_tail_upper(left, mark_stop, mesh, z_panels)
    assert 0 < left < mark_stop and (1 - (cap - 1) * left) / mark_stop < 4

    def boxes(index, small_count, last_lower, sum_low, sum_high, volume):
        if index == cap - 1:
            lower = max(last_lower, mark_stop)
            upper = (1 - sum_low) / 2
            if lower < upper:
                total_low, total_high = 1 - sum_high, 1 - sum_low
                assert upper < total_low and total_high / lower < 4
                remainder = rough_remainder_log(lower, upper, total_low, total_high, z_panels)
                charge = (cap - small_count) * volume * remainder / total_low
                yield (charge * SCALE).__ceil__()
            return
        lower = max(last_lower, left if index < small_count else mark_stop)
        upper = (1 - sum_low) / (cap + 1 - index)
        if index < small_count:
            upper = min(upper, mark_stop)
        for low, high in cells(lower, upper, mesh):
            yield from boxes(index + 1, small_count, low, sum_low + low, sum_high + high,
                             volume * (high - low) / low)

    return Q(sum(unit for small_count in range(cap)
                 for unit in boxes(0, small_count, left, Q(0), Q(0), Q(1))), SCALE)


def adaptive_bad_tail_gain(left, other, cutoff, weight, bad, rank, inverse_rate, step):
    """Lower saving for one inverse arm using disjoint actual smallest-factor prefixes."""
    from OrderedCompanionCertificate import BUCH, GRID, UNITS, logmass, product_cdf, residual_tail

    a, b, c, d = (int(cut * GRID) for cut in (left, cutoff, other, bad))
    assert (left, cutoff, other, bad) == tuple(Q(cut, GRID) for cut in (a, b, c, d))
    level = (LEVEL * GRID).__floor__()
    assert d % step == 0
    sums = np.arange(0, level, step, dtype=np.int64)
    labels = np.arange(d, 1600, step, dtype=np.int64)
    label_grid = labels // step
    label_indices = np.arange(len(labels))
    log_weights = np.array([logmass(int(y), int(y) + step) for y in labels], dtype=np.int64)
    weights = (log_weights, log_weights * log_weights // (2 * UNITS))
    unavailable = 10**16
    probability_step = 3
    radii = (level - sums - step) // (2 * probability_step) - 3
    forward = np.empty((len(sums), len(labels)), dtype=np.int64)
    for j, y in enumerate(labels.tolist()):
        cdf = product_cdf(b, y, c, probability_step)
        numerator = weight * a * d * UNITS**2
        entries = []
        for radius in radii.tolist():
            if radius < 0:
                entries.append(unavailable)
                continue
            mass = int(cdf[min(radius, len(cdf) - 1)])
            entries.append(-(-numerator // (b * y * mass)) if mass else unavailable)
        forward[:, j] = entries

    previous = []
    rate = (inverse_rate * UNITS).__floor__()
    upper_sums = sums + step
    for order in range(2, rank + 1):
        angle = residual_tail(order, GRID // d + 2)
        weighted = np.array([rate * value // UNITS for value in angle], dtype=np.int64)
        indices = (GRID - upper_sums)[:, None] * BUCH // labels[None, :]
        reverse = weighted[indices] * GRID // (GRID - sums)[:, None]
        current = np.maximum(0, reverse - forward)
        current[upper_sums[:, None] + order * labels[None, :] >= GRID] = 0
        for i, high_sum in enumerate(upper_sums.tolist()):
            continued = np.zeros(len(labels), dtype=np.int64)
            for count, child in enumerate(reversed(previous), start=1):
                finish = min((GRID - high_sum) // order - step,
                             int(sums[-1] - sums[i]) // count - step, int(labels[-2]))
                stop = int(np.searchsorted(labels, finish, side="right"))
                if not stop:
                    continue
                child_sums = i + count * label_grid[:stop]
                child_cutoff = label_indices[:stop] + 1
                child_gain = child[child_sums, child_cutoff]
                for offset in range(1, count + 1):
                    child_gain = np.minimum(child_gain, child[child_sums + offset, child_cutoff])
                # Exactly one and exactly two labels in the first occupied cell are disjoint.
                assert int(child_gain.max()) * int(weights[count - 1][:stop].max()) < 2**63
                gain_mass = child_gain * weights[count - 1][:stop] // UNITS
                continued[:stop] += np.cumsum(gain_mass[::-1])[::-1]
            current[i] = np.maximum(current[i], continued)
        previous = (previous + [current])[-2:]
    return Q(int(previous[-1][0, 0]), UNITS)


def bad_tail_bound(left, mark_stop, other, bad, cap, primary_cap, radius, euler_factor,
                   mesh, prefix_step):
    total_rate = gain = Q(0)
    for cutoff, weight in ((left, primary_cap - 1), (mark_stop, 1)):
        rate = weight * euler_factor / triple_area_lower(radius, cutoff, other, radius, mesh)
        total_rate += rate
        if prefix_step is not None:
            gain += adaptive_bad_tail_gain(left, other, cutoff, weight, bad, cap + 1, rate, prefix_step)
    return total_rate, total_rate * buchstab_tail_upper(bad, cap + 1, 4000), gain


def certify(left, mark_stop, center, center_cap, mesh, area_mesh, primary_cap=3):
    assert 0 < left < mark_stop < Q(1, 4) and 0 < center < Q(1, 4)
    radius = LEVEL / 2
    euler_factor = EULER_UPPER**2 * left * center
    baseline, chosen = vector_lower(left, center, 2000)
    mark = forward_mark_upper(left, center, mark_stop, mesh, area_mesh)
    v_angle = actual_v_tail_order_upper(left, mark_stop, primary_cap, mesh, 0)
    v_debit = euler_factor * v_angle / selberg_area_lower(radius, center, radius, area_mesh)
    t_angle = buchstab_tail_upper(center, center_cap + 1, 4000)
    t_debit = euler_factor * t_angle * (
        (primary_cap - 1) / selberg_area_lower(radius, left, radius, area_mesh)
        + 1 / selberg_area_lower(radius, mark_stop, radius, area_mesh)
    )
    net = primary_cap * baseline - mark - v_debit - t_debit
    print("center initial level", chosen, flush=True)
    for label, value, upward in (
        ("scaled positive lower", primary_cap * baseline, False),
        ("one true v mark upper", mark, True),
        ("true v bad rank weighted angle upper", v_angle, True),
        ("true v bad rank debit upper", v_debit, True),
        ("true t bad rank angle upper", t_angle, True),
        ("true t bad rank debit upper", t_debit, True),
        ("same-ledger net lower", net, False),
    ):
        units = (value * SCALE).__ceil__() if upward else (value * SCALE).__floor__()
        print(label, units, "/", SCALE, flush=True)
    assert net > 0
    return net


def certify_outer(left, mark_stop, center, center_cap, outer, outer_cap, mesh, area_mesh,
                  must_pass=True, verbose=True, z_panels=8, prefix_step=None, center_step=None,
                  center_largest=None, outer_short=None, primary_cap=3):
    assert 0 < left < mark_stop < Q(1, 4) and 0 < center < Q(1, 4) and 0 < outer < left
    radius = LEVEL / 2
    euler_factor = EULER_UPPER**3 * left * center * outer
    baseline, chosen = triple_vector_lower(left, center, outer, 1000)
    mark_units = 0
    for low, high in cells(left, mark_stop, mesh):
        area = triple_area_lower(left, center, outer, (LEVEL - high) / 2, area_mesh)
        debit = euler_factor * log_interval(high / low, 6)[1] / area
        mark_units += (debit * SCALE).__ceil__()
    mark = Q(mark_units, SCALE)
    v_angle = actual_v_tail_order_upper(left, mark_stop, primary_cap, mesh, z_panels)
    v_debit = euler_factor * v_angle / triple_area_lower(radius, center, outer, radius, area_mesh)
    center_rate, t_debit, center_gain = bad_tail_bound(left, mark_stop, outer, center, center_cap,
                                                       primary_cap, radius, euler_factor, area_mesh,
                                                       center_step)
    outer_rate, u_debit, outer_gain = bad_tail_bound(left, mark_stop, center, outer, outer_cap,
                                                     primary_cap, radius, euler_factor, area_mesh,
                                                     prefix_step)
    center_shape = Q(0)
    if center_largest is not None:
        from CheckChen39CenterShapeSol import smooth_strip_mass

        center_shape = center_rate * smooth_strip_mass(center_largest, 4000, center, 2, center_cap)
    outer_shape = Q(0)
    if outer_short is not None:
        from Chen39P9ShortFactorCertificate import UNITS, exact_layer_tables

        labels = exact_layer_tables(outer_cap, 4000, 1 / outer_short)
        total_angle = Q(labels[outer_cap][(4000 / outer_short).__ceil__()], UNITS)
        outer_shape = outer_rate * total_angle
    net = primary_cap * baseline - mark - v_debit - t_debit - u_debit + outer_gain + center_gain
    net -= center_shape + outer_shape
    if verbose:
        print("center and outer initial levels", *chosen, flush=True)
        for label, value, upward in (
            ("scaled positive lower", primary_cap * baseline, False),
            ("one true v mark upper", mark, True),
            ("true v bad rank debit upper", v_debit, True),
            ("true t bad rank debit upper", t_debit, True),
            ("true outer u bad rank debit upper", u_debit, True),
            ("center minimum-factor prefix gain lower", center_gain, False),
            ("outer minimum-factor prefix gain lower", outer_gain, False),
            ("center all-small factors debit upper", center_shape, True),
            ("outer terminal-rank missing small factor debit upper", outer_shape, True),
            ("same-ledger net lower", net, False),
        ):
            units = (value * SCALE).__ceil__() if upward else (value * SCALE).__floor__()
            print(label, units, "/", SCALE, flush=True)
    if must_pass:
        assert net > 0
    return net


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--primary-rough", type=Q, default=Q(".071"))
    parser.add_argument("--primary-cap", type=int, choices=(3, 4), default=3)
    parser.add_argument("--mark-stop", type=Q, default=Q(".238"))
    parser.add_argument("--center-rough", type=Q, default=Q(".051"))
    parser.add_argument("--center-cap", type=int, default=5)
    parser.add_argument("--outer-rough", type=Q)
    parser.add_argument("--outer-cap", type=int, default=12)
    parser.add_argument("--outer-prefix", type=int)
    parser.add_argument("--center-prefix", type=int)
    parser.add_argument("--center-largest", type=Q)
    parser.add_argument("--outer-short", type=Q)
    parser.add_argument("--mesh", type=int, default=1000)
    parser.add_argument("--area-mesh", type=int, default=4000)
    args = parser.parse_args()
    if args.outer_rough is None:
        certify(args.primary_rough, args.mark_stop, args.center_rough,
                args.center_cap, args.mesh, args.area_mesh, args.primary_cap)
    else:
        certify_outer(args.primary_rough, args.mark_stop, args.center_rough, args.center_cap,
                      args.outer_rough, args.outer_cap, args.mesh, args.area_mesh,
                      prefix_step=args.outer_prefix, center_step=args.center_prefix,
                      center_largest=args.center_largest, outer_short=args.outer_short,
                      primary_cap=args.primary_cap)
