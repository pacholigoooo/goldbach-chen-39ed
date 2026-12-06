"""Outward rational ledger for the ordinary shifted-prime P2 bound."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache

ROUGH = Q(7, 25)
PANELS = (
    (ROUGH, Q(3, 10), (0, 1), (Q(3, 5), -1), (Q(3, 5), 0, 0)),
    (ROUGH, Q(3, 10), (Q(3, 5), -1), (Q(5, 8), -1), (0, 1, 1)),
    (Q(3, 10), Q(5, 16), (0, 1), (Q(5, 8), -1), (0, 1, 1)),
    (ROUGH, Q(5, 16), (Q(5, 8), -1), (Q(1, 2), Q(-1, 2)), (1, Q(-3, 5), Q(-3, 5))),
    (Q(5, 16), Q(1, 3), (0, 1), (Q(1, 2), Q(-1, 2)), (1, Q(-3, 5), Q(-3, 5))),
)
ACCURACY = 10**15


def log_interval(value, terms=30):
    z = (Q(value) - 1) / (Q(value) + 1)
    assert 0 <= z < 1
    left = 2 * sum(z**(2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = 2 * z**(2 * terms + 1) / ((2 * terms + 1) * (1 - z**2))
    return left, left + tail


def certify_panel(panel, mesh):
    first, last, lower, upper, level = panel
    scale = 12000 * mesh**2

    def integral_units(value):
        exact = scale * value
        whole = int(exact)
        assert exact == whole
        return whole

    roots = [first + (last - first) * Q(i, mesh) for i in range(mesh + 1)]
    left = [integral_units(lower[0] + lower[1] * x) for x in roots]
    width = [integral_units(upper[0] + upper[1] * x) - a for x, a in zip(roots, left)]
    t = [integral_units(x) for x in roots]
    assert all(h >= 0 and h % mesh == 0 for h in width)

    a, b, c = (int(5 * coefficient) for coefficient in level)
    assert (Q(a, 5), Q(b, 5), Q(c, 5)) == level
    width_in_t = integral_units(last - first)
    mass = 0
    for i in range(mesh):
        t_min = t[i]
        delta = (width[i] // mesh, width[i + 1] // mesh)
        height = max(width[i], width[i + 1])
        numerator = 10 * width_in_t * height * scale**2 * ACCURACY
        for j in range(mesh):
            u_left = left[i] + delta[0] * j
            u_right = left[i + 1] + delta[1] * j
            u_min = min(u_left, u_right)
            w_min = min(scale - t[i] - u_left - delta[0],
                        scale - t[i + 1] - u_right - delta[1])
            level_min = min(a * scale + b * t[i] + c * u_left + min(0, c * delta[0]),
                            a * scale + b * t[i + 1] + c * u_right + min(0, c * delta[1]))
            denominator = mesh**2 * t_min * u_min * w_min * level_min
            assert denominator > 0
            mass += (numerator + denominator - 1) // denominator
    return Q(mass, ACCURACY)


def certify(mesh, beta, rough=None, first_patch=None, initial_patch=None):
    a = ROUGH if rough is None else rough
    assert Q(1, 4) < a <= beta <= Q(1, 3)
    initial = Q(7, 2) * log_interval(3)[0] - 4 * log_interval(2)[1]
    survivors = initial - 2 * log_interval(3 * a / (2 - 5 * a))[1]
    triple = (
        sum(certify_panel(panel, mesh) for panel in PANELS)
        if rough is None else largest_factor_triple_upper(a, mesh)
    )
    small_pair = Q(10, 3) * log_interval(beta * (1 - a) / (a * (1 - beta)))[1]
    gains = Q(0)
    if first_patch is not None:
        gain = first_patch_gain(first_patch)
        print("marked triple replacement gain lower", (gain * 10**12).__floor__(), "/ 10^12", flush=True)
        gains += gain
    if initial_patch is not None:
        gain = initial_patch_gain(initial_patch)
        print("initial triple replacement gain lower", (gain * 10**12).__floor__(), "/ 10^12", flush=True)
        gains += gain
    margin = survivors + gains - triple - small_pair
    for label, value, upward in (
        ("ordinary survivor lower", survivors, False),
        ("three-prime debit upper", triple, True),
        ("small two-prime debit upper", small_pair, True),
        ("net lower", margin, False),
    ):
        scaled = value * 10**12
        rounded = scaled.__ceil__() if upward else scaled.__floor__()
        print(label, rounded, "/ 10^12", flush=True)
    assert margin > 0
    if rough is None and mesh == 512 and beta == Q(".2927"):
        assert margin > Q(".000310919519")
    return margin


PATCH_UNITS = 10**18
UPPER_TABLE_MESH = 4096
PATCH_MAX_PARAMETER = 12


@cache
def patch_upper_table():
    """Enclose the delay equations for normalized upper and lower linear sieves."""
    mesh = UPPER_TABLE_MESH
    last = PATCH_MAX_PARAMETER * mesh
    error_denom = 3 * mesh**3
    error = (PATCH_UNITS + error_denom - 1) // error_denom
    upper_lo = [PATCH_UNITS] * (3 * mesh + 1) + [0] * (last - 3 * mesh)
    upper_hi = upper_lo.copy()
    lower_lo = [0] * (last + 1)
    lower_hi = lower_lo.copy()
    for index in range(2 * mesh, last):
        j = index - mesh
        denominator = 2 * j * (j + 1)
        lo = (upper_lo[j] * (j + 1) + upper_lo[j + 1] * j) // denominator
        hi = (upper_hi[j] * (j + 1) + upper_hi[j + 1] * j + denominator - 1) // denominator
        lower_lo[index + 1] = lower_lo[index] + lo - error
        lower_hi[index + 1] = lower_hi[index] + hi + error
        if index >= 3 * mesh:
            lo = (lower_lo[j] * (j + 1) + lower_lo[j + 1] * j) // denominator
            hi = (lower_hi[j] * (j + 1) + lower_hi[j + 1] * j + denominator - 1) // denominator
            upper_lo[index + 1] = upper_lo[index] + lo - error
            upper_hi[index + 1] = upper_hi[index] + hi + error
    return upper_lo, upper_hi


def normalized_upper_units(numerator, denominator, upward, table):
    """Whole-number outside endpoints for exp(-gamma) F(numerator/denominator)."""
    if numerator <= 3 * denominator:
        multiplier = PATCH_UNITS
    else:
        index = UPPER_TABLE_MESH * numerator
        index = (index + (denominator - 1 if upward else 0)) // denominator
        multiplier = table[1 if upward else 0][index]
    return (2 * multiplier * denominator + (numerator - 1 if upward else 0)) // numerator


def convex_patch_credit(e_max, v_min, v_max, level_gain, table):
    """Compare at the upper base parameter and lower increment within the table."""
    if e_max >= PATCH_MAX_PARAMETER * v_min:
        return 0
    lower = normalized_upper_units(e_max, v_min, False, table)
    later_denom = v_min * v_max
    later_numer = min(PATCH_MAX_PARAMETER * later_denom, e_max * v_max + level_gain * v_min)
    higher = normalized_upper_units(later_numer, later_denom, True, table)
    return max(0, lower - higher)


def first_patch_gain(mesh, last_mark=Q(1, 4)):
    """Certify the explicit linear-sieve part of the marked three-factor patch."""
    import numpy as np

    assert 4 <= mesh <= 128
    coords = np.arange(1, mesh - 1, dtype=np.int64)
    i, j, k = np.meshgrid(coords, coords, coords, indexing="ij")
    scale = 8 * 2688 * mesh**3
    best = [np.full(i.shape, scale, dtype=np.int64) for _ in range(5)]
    first_gate = best[0].copy()
    second_gate = best[0].copy()
    t_max = np.zeros(i.shape, dtype=np.int64)
    u_max = t_max.copy()
    v_max = t_max.copy()
    v_min = best[0].copy()
    e_max = t_max.copy()

    for t_corner in (0, 1):
        t = 8 * (4 * mesh + 3 * (i + t_corner)) * 96 * mesh**2
        r_numerator = 24 * mesh - 3 * (i + t_corner)
        l0 = (scale + t) // 2
        for u_corner in (0, 1):
            u = 8 * r_numerator * (3 * mesh + 13 * (j + u_corner)) * mesh
            for v_corner in (0, 1):
                v = 8 * r_numerator * (3 * mesh**2 + 13 * (j + u_corner) * (k + v_corner))
                residual = (scale - t) // 2 - u - v
                corner_bounds = (
                    np.minimum(u // 2, (scale - 4 * t - 3 * u) // 2),
                    np.minimum((u + v) // 2, (scale - 4 * t - 3 * u - 3 * v) // 2),
                    np.minimum((scale - 4 * t - 3 * v) // 8, (scale - t - 4 * u) // 2),
                    np.minimum(v // 2, (scale - 4 * t - 3 * v) // 2),
                    np.minimum((u + v - t) // 2, (scale - t - 3 * u - 3 * v) // 2),
                )
                best = [np.minimum(old, bound) for old, bound in zip(best, corner_bounds)]
                first_gate = np.minimum(first_gate, l0 - (t + 2 * u + v))
                second_gate = np.minimum(second_gate, l0 - (2 * t + u + v))
                t_max = np.maximum(t_max, t)
                u_max = np.maximum(u_max, u)
                v_max = np.maximum(v_max, v)
                v_min = np.minimum(v_min, v)
                e_max = np.maximum(e_max, residual)

    # Reserve one fixed-point unit in both the actual level and the active gate.
    best = [row - 1 for row in best]
    best[3] = np.where(best[3] + first_gate > 0, best[3], 0)
    best[4] = np.where(best[4] + second_gate > 0, best[4], 0)
    level_gain = np.maximum.reduce(best)
    chosen = (level_gain > 0) & (e_max < PATCH_MAX_PARAMETER * v_min)
    if last_mark < Q(1, 4):
        chosen &= t_max <= (scale * last_mark).__floor__()
    table = patch_upper_table()
    total = 0
    for values in zip(
        t_max[chosen], u_max[chosen], v_max[chosen], v_min[chosen],
        e_max[chosen], level_gain[chosen], j[chosen]
    ):
        t, u, v, v_lower, e0, dj, index = map(int, values)
        min_radius = (scale - t) // 2
        numerator = 3 * 13**2 * index * min_radius**2 * scale**2
        denominator = 28 * 48**2 * mesh**4 * t * u * v
        generic = convex_patch_credit(e0, v_lower, v, dj, table) * numerator // (denominator * v)
        # Apply the exact 2/s formula whenever the comparison can stay below 3.
        direct_gain = max(0, min(dj, 3 * v_lower - e0))
        direct = 2 * PATCH_UNITS * direct_gain * numerator // (denominator * e0 * (e0 + direct_gain))
        total += max(generic, direct)
    return Q(total, PATCH_UNITS)


def initial_patch_gain(mesh):
    """Certify three-factor upper-tail replacements inside the initial lower sieve."""
    import numpy as np

    assert 4 <= mesh <= 128
    coords = np.arange(1, mesh - 1, dtype=np.int64)
    i, j, k = np.meshgrid(coords, coords, coords, indexing="ij")
    scale = 8 * 3584 * mesh**3
    cut = 161 * scale // 3584
    base = 4 * scale // 7
    best = [np.full(i.shape, scale, dtype=np.int64) for _ in range(4)]
    first_gate = best[0].copy()
    second_gate = best[0].copy()
    t_max = np.zeros(i.shape, dtype=np.int64)
    u_max = t_max.copy()
    v_max = t_max.copy()
    t_min = best[0].copy()
    u_min = best[0].copy()
    v_min = best[0].copy()
    e_max = t_max.copy()

    for t_corner in (0, 1):
        t = 8 * (280 * mesh + 232 * (i + t_corner)) * mesh**2
        for u_corner in (0, 1):
            u_offset = (119 * mesh + 232 * (i + t_corner)) * (j + u_corner)
            u = 8 * (161 * mesh**2 + u_offset) * mesh
            for v_corner in (0, 1):
                v = 8 * (161 * mesh**3 + u_offset * (k + v_corner))
                residual = base - t - u - v
                subsets = (t + u, t + u + v, t + v, u + v)
                corner_bounds = [np.minimum((s - scale // 7) // 2, (6 * scale // 7 - 3 * s) // 2) for s in subsets]
                best = [np.minimum(old, bound) for old, bound in zip(best, corner_bounds)]
                first_gate = np.minimum(first_gate, base - (t + v + 2 * u))
                second_gate = np.minimum(second_gate, base - (u + v + 2 * t))
                t_max = np.maximum(t_max, t)
                u_max = np.maximum(u_max, u)
                v_max = np.maximum(v_max, v)
                t_min = np.minimum(t_min, t)
                u_min = np.minimum(u_min, u)
                v_min = np.minimum(v_min, v)
                e_max = np.maximum(e_max, residual)

    best = [row - 1 for row in best]
    best[2] = np.where(best[2] + first_gate > 0, best[2], 0)
    best[3] = np.where(best[3] + second_gate > 0, best[3], 0)
    level_gain = np.maximum.reduce(best)
    chosen = (level_gain > 0) & (e_max < PATCH_MAX_PARAMETER * v_min)
    table = patch_upper_table()
    total = 0
    for values in zip(
        t_max[chosen], u_max[chosen], v_max[chosen], t_min[chosen], u_min[chosen],
        v_min[chosen], e_max[chosen], level_gain[chosen]
    ):
        t, u, v, t_lower, u_lower, v_lower, e0, dj = map(int, values)
        numerator = 232 * (t_lower - cut) * (u_lower - cut) * scale**2
        denominator = 3584 * mesh**3 * t * u * v
        generic = convex_patch_credit(e0, v_lower, v, dj, table) * numerator // (denominator * v)
        direct_gain = max(0, min(dj, 3 * v_lower - e0))
        direct = 2 * PATCH_UNITS * direct_gain * numerator // (denominator * e0 * (e0 + direct_gain))
        total += max(generic, direct)
    return Q(total, PATCH_UNITS)


def buchstab_tail_upper(rough, rank, mesh=4000):
    """Integral of the true ordered angular layers of rank at least rank."""
    units = 10**12
    end = (mesh / rough).__ceil__()
    previous = [0] * (end + 1)
    for i in range(mesh, min(2 * mesh, end) + 1):
        previous[i] = units
    for i in range(2 * mesh + 1, end + 1):
        right = i - mesh
        previous[i] = previous[i - 1] + (previous[right] + right - 2) // (right - 1)
    for _ in range(2, rank + 1):
        current = [0] * (end + 1)
        for i in range(2 * mesh + 1, end + 1):
            right = i - mesh
            current[i] = current[i - 1] + (previous[right] + right - 2) // (right - 1)
        previous = current
    return Q(previous[end], units)


def largest_factor_triple_upper(rough, mesh):
    """Use the level from the largest prime, or the level .6 of the smallest."""
    first, last = Q(1, 3), 1 - 2 * rough
    breaks = sorted({first, last, (1 - rough) / 2, Q(3, 8), Q(2, 5)})
    breaks = [point for point in breaks if first <= point <= last]
    units = 0
    midpoint_error = Q(0)
    for begin, end in zip(breaks, breaks[1:]):
        width = (end - begin) / mesh
        midpoint_error += Q(10000, 24 * mesh**2) * (end - begin)**3
        for i in range(mesh):
            p = begin + (i + Q(1, 2)) * width
            lower = max(rough, 1 - 2 * p)
            level = max(Q(3, 5), min(1 - p, (2 + 3 * p) / 5))
            upper_log = log_interval((1 - p - lower) / lower)[1]
            contribution = width * 2 * upper_log / (p * (1 - p) * level)
            units += (ACCURACY * contribution).__ceil__()
    return Q(units, ACCURACY) + midpoint_error


def linear_upper_multiplier(s, mesh=4096):
    """Outward bound for s F(s)/(2 exp(gamma)), for 3 <= s <= 5."""
    assert 3 <= s <= 5
    step = (s - 3) / mesh
    lower = upper = 0
    for i in range(mesh + 1):
        x = 1 + i * step
        lo, hi = log_interval(x)
        if i < mesh:
            lower += (ACCURACY * step * lo / (x + 1)).__floor__()
        if i > 0:
            upper += (ACCURACY * step * hi / (x + 1)).__ceil__()
    return 1 + Q(lower, ACCURACY), 1 + Q(upper, ACCURACY)


def certify_mixed_geometry(mesh):
    rough = Q(".202")
    initial_level = Q(".55")
    high_loss = Q(".02")
    high_upper_depth = Q("3.2")
    euler_lo = Q("1.7810724175")
    euler_hi = Q("1.7810724185")
    high_multiplier = linear_upper_multiplier(high_upper_depth)[1]
    first_cut = Q(1, 7)
    mark_base = Q(1, 2) - high_loss
    initial = 2 / initial_level * log_interval(7 * initial_level - 1)[0]
    mark_ratio = rough * (mark_base - first_cut / 2) / (first_cut * (mark_base - rough / 2))
    marks = high_multiplier * (2 / mark_base) * log_interval(mark_ratio)[1]
    products = largest_factor_triple_upper(rough, mesh) + Q(10, 3) * buchstab_tail_upper(rough, 4)
    reverse = high_multiplier * Q(3, 5) / (Q(3, 5) - high_loss) * products
    leg = initial - marks - reverse
    ordinary_upper = 2 / initial_level * linear_upper_multiplier(7 * initial_level)[1]
    transverse_tail = Q(".475731526048")
    fixed_reverse = high_multiplier * (2 / Q(".58")) * buchstab_tail_upper(rough, 3)
    fixed_leg = initial - marks - fixed_reverse
    cap = Q(".574")
    cap_mark = 2 * (cap - mark_base)
    low_mark_ratio = cap_mark * (mark_base - first_cut / 2) / (first_cut * (mark_base - cap_mark / 2))
    high_mark_ratio = rough * (cap - cap_mark) / (cap_mark * (cap - rough))
    capped_marks = high_multiplier * (
        (2 / mark_base) * log_interval(low_mark_ratio)[1]
        + (2 / cap) * log_interval(high_mark_ratio)[1]
    )
    capped_reverse = high_multiplier * (2 / cap) * buchstab_tail_upper(rough, 3)
    capped_leg = initial - capped_marks - capped_reverse
    direct_level, direct_inverse_level = Q(".56"), Q(".54")
    direct_upper = 2 / direct_level
    direct_initial = direct_upper * log_interval(direct_level / rough - 1)[0]
    direct_reverse = high_multiplier * (2 / direct_inverse_level) * buchstab_tail_upper(rough, 3)
    direct_leg = direct_initial - direct_reverse
    for label, high_net, high_upper, low_depth in (
        ("angular inverse level, reduced by .02", leg, ordinary_upper, Q("4.05")),
        ("uniform .58 inverse level", fixed_leg, ordinary_upper, Q("4.10")),
        ("uniform .574 cap", capped_leg, ordinary_upper, Q("4.10")),
        ("direct .56 lower sieve and uniform .54 inverse level", direct_leg, direct_upper, Q("4.5")),
    ):
        low_lo, low_hi = linear_upper_multiplier(low_depth)
        low_upper_lo = 2 * euler_lo * low_lo / low_depth
        low_upper_hi = 2 * euler_hi * low_hi / low_depth
        low_lower = 2 * euler_lo * log_interval(low_depth - 1)[0] / low_depth
        mixed = low_upper_lo * high_net - (low_upper_hi - low_lower) * high_upper
        print(label, flush=True)
        for field, value in (
            ("reduced high-level coefficient lower", high_net),
            ("mixed-sieve coefficient lower", mixed),
            ("comparison to the certified .005 prefix tail", mixed - transverse_tail),
        ):
            print(field, (value * 10**12).__floor__(), "/ 10^12", flush=True)
        assert mixed > transverse_tail


def balanced_pair_debit(cutoff, mesh, li_level):
    """Upper cost of actual semiprimes with smaller factor exponent above cutoff."""
    assert Q(3, 8) <= cutoff < Q(1, 2)
    if not li_level:
        return 2 * log_interval((1 - cutoff) / cutoff)[1] + 4 - 2 / (1 - cutoff)
    width = (Q(1, 2) - cutoff) / mesh
    units = 0
    for i in range(mesh):
        low, high = cutoff + i * width, cutoff + (i + 1) * width
        li = min((1 + 3 * low) / 4, (32 + 68 * low) / 107) - Q(".0005")
        level = max(1 - high, li)
        units += (2 * width * ACCURACY / (low * (1 - low) * level)).__ceil__()
    return Q(units, ACCURACY)


def certify_chen_base(mesh, rough, center_rough, balanced_cut=None, balanced_li=False,
                      first_patch=None, initial_patch=None):
    assert Q(1, 5) < rough < Q(1, 3)
    assert 0 < center_rough < rough
    initial = Q(7, 2) * log_interval(3)[0]
    if rough <= Q(1, 4):
        survivors = initial - 4 * log_interval(6 * rough / (1 - rough))[1]
    else:
        survivors = initial - 4 * log_interval(2)[1]
        survivors -= 2 * log_interval(3 * rough / (2 - 5 * rough))[1]
    triple = largest_factor_triple_upper(rough, mesh)
    four = Q(10, 3) * buchstab_tail_upper(rough, 4)
    net = survivors - triple - four
    if balanced_cut is not None:
        first_gain = first_patch_gain(first_patch, rough) if first_patch is not None else Q(0)
        initial_gain = initial_patch_gain(initial_patch) if initial_patch is not None else Q(0)
        debit = balanced_pair_debit(balanced_cut, mesh, balanced_li)
        for label, value, upward in (
            ("one-shift genuine Chen base lower", net, False),
            ("marked triple replacement gain lower", first_gain, False),
            ("initial triple replacement gain lower", initial_gain, False),
            ("balanced two-prime debit upper", debit, True),
            ("remaining lower", net + first_gain + initial_gain - debit, False),
        ):
            scaled = value * 10**12
            bound = scaled.__ceil__() if upward else scaled.__floor__()
            print(label, bound, "/ 10^12", flush=True)
        assert net + first_gain + initial_gain > debit
        return net + first_gain + initial_gain - debit
    radius = Q(".24999")
    area = radius**2 / 2 - max(0, radius - rough)**3 / (6 * rough)
    euler_upper = Q(3562144837, 2000000000)
    tail = euler_upper * center_rough * buchstab_tail_upper(center_rough, 10) / area
    for label, value, upward in (
        ("ordinary survivor lower", survivors, False),
        ("three-prime debit upper", triple, True),
        ("four-prime debit upper", four, True),
        ("one-shift genuine Chen base lower", net, False),
        ("physical center P9 debit upper", tail, True),
        ("maximum combined loss budget lower", net - tail, False),
    ):
        scaled = value * 10**12
        bound = scaled.__ceil__() if upward else scaled.__floor__()
        print(label, bound, "/ 10^12", flush=True)
    return net, tail


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--mesh", type=int, default=512)
    parser.add_argument("--beta", type=Q, default=Q(".2927"))
    parser.add_argument("--ordinary-rough", type=Q)
    parser.add_argument("--first-patch", type=int)
    parser.add_argument("--initial-patch", type=int)
    parser.add_argument("--chen-base", type=Q)
    parser.add_argument("--balanced-cut", type=Q)
    parser.add_argument("--balanced-li", action="store_true")
    parser.add_argument("--center-rough", type=Q, default=Q(".005"))
    parser.add_argument("--mixed-geometry", action="store_true")
    args = parser.parse_args()
    assert args.mesh > 0
    if args.mixed_geometry:
        certify_mixed_geometry(args.mesh)
    elif args.chen_base is None:
        certify(args.mesh, args.beta, args.ordinary_rough, args.first_patch, args.initial_patch)
    else:
        certify_chen_base(args.mesh, args.chen_base, args.center_rough, args.balanced_cut,
                          args.balanced_li, args.first_patch, args.initial_patch)
