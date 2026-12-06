"""Outward calculations for a piecewise-marked three-color sieve."""

from argparse import ArgumentParser
from array import array
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache, lru_cache
from math import factorial, prod

from CheckChen39FractionalMarksSol import (
    EULER_HI,
    EULER_LO,
    LEVEL,
    RADIUS,
    SCALE,
    ceil_div,
    check_euler,
    convolve,
)


PRIMARY, CENTER, OUTER, FIRST_CENTER = map(Q, (".034", ".071", ".021", ".044"))
BREAKS = tuple(map(Q, (".034", ".056", ".084", ".120", ".160", ".204", ".252", "1")))
PENALTIES = (34, 33, 32, 22, 12, 0, 0)
ACTIVATION_BREAKS = tuple(map(Q, (
    ".034", ".056", ".084", ".120", ".131", ".160", ".168", ".195", ".204", ".252", "1",
)))
ACTIVATION_WEIGHTS = (34, 33, 32, 22, 22, 12, 12, 12, 0, 0)
ORIGINAL = (100,) * len(ACTIVATION_WEIGHTS)
INFLATED_CENTER = (104, 113, 133, 187, 217, 363, 449, 830, 100, 100)
INFLATED_OUTER = (107, 121, 156, 259, 318, 653, 830, 830, 100, 100)
MIXED_CENTER = (149, 175, 227, 353, 421, 756, 830, 830, 100, 100)
MIXED_OUTER = (147, 180, 250, 452, 452, 620, 802, 830, 100, 100)
EULER_FACTOR = EULER_HI**3 * PRIMARY * CENTER * OUTER
AREA_MESH = 16000
AREA_SCALE = (AREA_MESH * SCALE)**3
RHO_MESH = 4000
LINEAR_MESH = 6000
LINEAR_SCALE = 10**13


@dataclass(frozen=True)
class Panel:
    primary: Q
    center: Q
    outer: Q
    breaks: tuple
    penalties: tuple
    activation_breaks: tuple
    activation_weights: tuple
    mark_unit: int = 100

    @property
    def euler_factor(self):
        return EULER_HI**3 * self.primary * self.center * self.outer

    @property
    def schedule(self):
        return (100,) * len(self.activation_weights)


SEVEN = Panel(PRIMARY, CENTER, OUTER, BREAKS, PENALTIES, ACTIVATION_BREAKS, ACTIVATION_WEIGHTS)


@cache
def linear_table():
    """Bound the increasing numerators s*f(s) and s*F(s) by rectangle sums."""
    mesh, unit = LINEAR_MESH, LINEAR_SCALE
    limit = 13 * mesh
    f_lower = [0] * (limit + 1)
    f_upper = f_lower.copy()
    F_lower = f_lower.copy()
    F_upper = f_lower.copy()
    f_low = f_high = 0
    F_low = F_high = unit
    for i in range(1, limit + 1):
        if i > 3 * mesh:
            F_low += f_lower[i - mesh - 1] // mesh
            F_high += ceil_div(f_upper[i - mesh], mesh)
        if i > 2 * mesh:
            f_low += F_lower[i - mesh] // mesh
            f_high += ceil_div(F_upper[i - mesh - 1], mesh)
        f_lower[i] = f_low * mesh // i
        f_upper[i] = ceil_div(f_high * mesh, i)
        F_lower[i] = F_low * mesh // i
        F_upper[i] = ceil_div(F_high * mesh, i)
    return f_lower, F_upper


def linear_at(depth):
    """Return a lower f and upper F at the indicated rational depth."""
    assert 0 < depth < 13
    f, F = linear_table()
    index = (depth * LINEAR_MESH).__floor__()
    return 2 * EULER_LO * Q(f[index], LINEAR_SCALE), 2 * EULER_HI * Q(F[index], LINEAR_SCALE)


def vector_lower(cutoffs, center_level, outer_level):
    levels = LEVEL - center_level - outer_level, center_level, outer_level
    assert sum(levels) == LEVEL
    (f, F), (g, G), (h, H) = [
        linear_at(level / cutoff)
        for level, cutoff in zip(levels, cutoffs)
    ]
    return f * G * H + F * g * H + F * G * h - 2 * F * G * H


def small_center_lower(cutoff=FIRST_CENTER, center_level=Q(".220"), outer_level=Q(".109"), panel=SEVEN):
    return panel.center / cutoff * vector_lower((panel.primary, cutoff, panel.outer), center_level, outer_level)


def integer_linear_upper(numer, denom, upper):
    index = min(12 * LINEAR_MESH, LINEAR_MESH * numer // denom)
    return upper[index]


@cache
def dickman_bounds():
    mesh = RHO_MESH
    lower = array("q", [SCALE]) * (38 * mesh + 1)
    upper = lower[:]
    error = ceil_div(SCALE, 2 * mesh**3)
    for i in range(mesh + 1, len(lower)):
        j = i - mesh
        denominator = 2 * i * (i - 1)
        higher_integral = ceil_div(i * upper[j - 1] + (i - 1) * upper[j], denominator)
        lower_integral = (i * lower[j - 1] + (i - 1) * lower[j]) // denominator
        # The second derivative of rho(t-1)/t has magnitude at most six on
        # each open unit interval. Mesh intervals do not straddle its breakpoints.
        lower[i] = max(0, lower[i - 1] - higher_integral - error)
        upper[i] = min(upper[i - 1], upper[i - 1] - lower_integral + error)
    return lower, upper


@lru_cache(maxsize=220)
def density(cutoff, upward=False):
    table = dickman_bounds()[upward]
    last = int(RADIUS * AREA_MESH) + 2
    num, den = cutoff.numerator, cutoff.denominator
    if upward:
        return [0] + [table[(i - 1) * RHO_MESH * den // (AREA_MESH * num)]
                      for i in range(1, last + 1)]
    return [0] + [table[ceil_div(i * RHO_MESH * den, AREA_MESH * num)]
                  for i in range(1, last + 1)]


def partial_cube_prefix(row, upward=False):
    """Use the two nonzero partial layers at the mesh radius."""
    total = 0
    prefix = []
    for i in range(len(row) - 2):
        total += row[i]
        numerator = 5 * row[i + 1] + row[i + 2]
        partial = ceil_div(numerator, 6) if upward else numerator // 6
        prefix.append(total + partial)
    return prefix


@cache
def area(first, second, third):
    last = int(RADIUS * AREA_MESH) + 2
    pair = convolve(density(first), density(second), last)
    return partial_cube_prefix(convolve(pair, density(third), last))


def base_area_pair(first, second):
    last = int(RADIUS * AREA_MESH) + 2
    return partial_cube_prefix(convolve(density(first), density(second), last))


def retuned_center_fee(mesh, cutoff=FIRST_CENTER, panel=SEVEN, try_linear=True):
    _, upper = linear_table()
    euler = (2 * EULER_HI / LINEAR_SCALE) ** 3
    pair_prefix = base_area_pair(panel.primary, panel.outer)
    result = 0
    for i in range((cutoff * mesh).__floor__(), (panel.center * mesh).__ceil__()):
        lo, hi = max(cutoff, Q(i, mesh)), min(panel.center, Q(i + 1, mesh))
        radius = ((LEVEL - hi) * AREA_MESH / 2).__floor__()
        row = density(lo)
        inverse_area = sum(row[j] * pair_prefix[radius - j] for j in range(1, radius + 1))
        upper_price = panel.euler_factor * AREA_SCALE / inverse_area
        if try_linear:
            available = ((LEVEL - hi) * 10000).__floor__()
            best = 8 * LINEAR_SCALE**3
            for v in range(1250, 1821, 10):
                f_v = integer_linear_upper(v * panel.primary.denominator, 10000 * panel.primary.numerator, upper)
                for o in range(790, 1171, 10):
                    t = available - v - o
                    if t <= 0:
                        continue
                    f_o = integer_linear_upper(o * panel.outer.denominator, 10000 * panel.outer.numerator, upper)
                    f_t = integer_linear_upper(t * hi.denominator, 10000 * hi.numerator, upper)
                    best = min(best, f_v * f_t * f_o)
            upper_price = min(upper_price, panel.center / lo * euler * best)
        val = (hi - lo) / lo * upper_price
        result += (SCALE * val).__ceil__()
    return Q(result, SCALE)


def forward_marks(panel=SEVEN):
    row = area(panel.primary, panel.center, panel.outer)
    factor = panel.euler_factor
    debit = 0
    for lo, hi, penalty in zip(panel.breaks, panel.breaks[1:], panel.penalties):
        if not penalty:
            continue
        first, last = int(lo * AREA_MESH), int(hi * AREA_MESH)
        assert Q(first, AREA_MESH) == lo and Q(last, AREA_MESH) == hi
        for j in range(first, last):
            radius = ((LEVEL * AREA_MESH - j - 1) / 2).__floor__()
            debit += ceil_div(
                SCALE * AREA_SCALE * factor.numerator * penalty,
                factor.denominator * row[radius] * (panel.mark_unit * j),
            )
    return Q(debit, SCALE)


def angular_penalty(mesh, panel=SEVEN, primary_cap=4):
    """Bound the actual primary rank tail after summing choices of the last axis."""
    boundaries = [int(x * mesh) for x in panel.breaks]
    assert all(Q(i, mesh) == x for i, x in zip(boundaries, panel.breaks))
    bands = list(zip(boundaries, boundaries[1:], panel.penalties))
    band_powers = []
    for lo, hi, weight in bands:
        powers = [[SCALE]]
        first = [ceil_div(SCALE, i) for i in range(lo, hi)]
        limit = mesh // lo
        for count in range(1, limit + 1):
            poly = convolve(powers[-1], first, mesh - count * lo)
            powers.append([ceil_div(a, SCALE * count) for a in poly])
        band_powers.append(powers)

    weighted = 0
    leaves = 0

    def visit(i, least, rank, penalty, poly):
        nonlocal weighted, leaves
        if i == len(bands):
            if rank < primary_cap:
                return
            leaves += 1
            for lo, hi, weight in bands:
                if penalty + weight >= panel.mark_unit:
                    continue
                # A box with rank unknown exponents has total width rank/mesh.
                start = max(0, mesh - hi - rank - least)
                stop = max(0, mesh - lo - least + 1)
                if start < stop:
                    weighted += (panel.mark_unit - penalty - weight) * sum(poly[start:stop])
            return
        lo, _, weight = bands[i]
        for count, power in enumerate(band_powers[i]):
            base = least + count * lo
            score = penalty + count * weight
            if base > mesh or score >= panel.mark_unit:
                break
            if not count:
                visit(i + 1, base, rank, score, poly)
                continue
            product = convolve(poly, power, mesh - base)
            visit(i + 1, base, rank + count, score, [ceil_div(x, SCALE) for x in product])

    visit(0, 0, 0, 0, [SCALE])
    result = Q(weighted, panel.mark_unit * SCALE)
    ordinary_area = area(RADIUS, panel.center, panel.outer)[int(RADIUS * AREA_MESH)]
    return result, panel.euler_factor * result * AREA_SCALE / ordinary_area, leaves


@cache
def activation_rows(schedule, upward=False, panel=SEVEN):
    limit = int(RADIUS * AREA_MESH) + 2
    first = int(panel.primary * AREA_MESH)
    one = [0] * (limit + 1)
    lo_shift = 0 if upward else 1
    hi_shift = -1 if upward else 0
    for lo, hi, penalty, multiplier in zip(
        panel.activation_breaks, panel.activation_breaks[1:], panel.activation_weights, schedule,
    ):
        for i in range(int(lo * AREA_MESH) + lo_shift, min(limit, int(hi * AREA_MESH) + hi_shift) + 1):
            numerator = SCALE * penalty * multiplier
            denominator = 100 * panel.mark_unit * i
            one[i] = ceil_div(numerator, denominator) if upward else numerator // denominator
    mass = [SCALE] + [0] * limit
    row = mass.copy()
    if not any(one):
        return row
    for j in range(1, limit // (first + lo_shift) + 1):
        product = convolve(mass, one, limit)
        mass = [ceil_div(x, j * SCALE) if upward else x // (j * SCALE) for x in product]
        if not any(mass):
            break
        row = [a + b for a, b in zip(row, mass)]
    return row


@cache
def activated_pair(other, schedule, upward, panel):
    limit = int(RADIUS * AREA_MESH) + 2
    pair = convolve(density(panel.primary, upward), density(other, upward), limit)
    product = convolve(pair, activation_rows(schedule, upward, panel), limit)
    return [ceil_div(x, SCALE) if upward else x // SCALE for x in product]


@lru_cache(maxsize=190)
def activated_area(other, third, schedule=ORIGINAL, upward=False, panel=SEVEN):
    limit = int(RADIUS * AREA_MESH) + 2
    product = convolve(activated_pair(other, schedule, upward, panel), density(third, upward), limit)
    return partial_cube_prefix(product, upward)


def restricted_schedule(schedule, trim):
    return (0,) * trim + schedule[trim:]


def verify_activation(other, schedule, fraction=Q(1), trim=0, panel=SEVEN):
    """Check the single-hit bound and exclude negative higher-degree terms."""
    radius = int(RADIUS * AREA_MESH)
    lower = activated_area(other, RADIUS, schedule, panel=panel)[radius]
    upper = activated_area(other, RADIUS, schedule, True, panel)
    if fraction < 1:
        restricted = restricted_schedule(schedule, trim)
        restricted_lower = activated_area(other, RADIUS, restricted, panel=panel)[radius]
        restricted_upper = activated_area(other, RADIUS, restricted, True, panel)
    active = []
    for i, (lo, penalty, multiplier) in enumerate(zip(panel.activation_breaks, panel.activation_weights, schedule)):
        assert 100 <= multiplier and penalty * multiplier <= 100 * panel.mark_unit
        if penalty:
            active.append((lo, Q(100, multiplier)))
        if not penalty or multiplier == 100:
            continue
        cap = ((RADIUS - lo) * AREA_MESH).__ceil__()
        ratio = fraction * Q(upper[cap], lower)
        if fraction < 1 and i >= trim:
            ratio += (1 - fraction) * Q(restricted_upper[cap], restricted_lower)
        assert ratio < 1 and (1 - ratio)**2 > 1 - Q(100, multiplier)
    for x, first in active:
        for y, second in active:
            for z, third in active:
                if x + y + z <= RADIUS:
                    assert first + second + third >= 1


@cache
def tail_tables(mesh, max_rank, least):
    end = (mesh / least).__ceil__()
    lower = array("q", [0]) * (end + 1)
    upper = lower[:]
    lower[mesh:2 * mesh + 1] = array("q", [SCALE]) * (mesh + 1)
    upper[mesh:2 * mesh + 1] = array("q", [SCALE]) * (mesh + 1)
    rows = [(lower, upper), (lower, upper)]
    for rank in range(1, max_rank + 1):
        if rank > 1:
            lower = array("q", [0]) * (end + 1)
            upper = lower[:]
        for i in range(2 * mesh + 1, end + 1):
            right = i - mesh
            old_lower, old_upper = rows[-1]
            lower[i] = lower[i - 1] + old_lower[right - 1] // right
            upper[i] = upper[i - 1] + ceil_div(old_upper[right], right - 1)
        if rank > 1:
            rows.append((lower, upper))
    return rows


def rank_tail(cutoff, other, rank, prefix_mesh, depth, schedule, fraction=Q(1), trim=0, panel=SEVEN):
    curve_mesh = 1800
    max_rank = max(8, rank)
    curves = tail_tables(curve_mesh, max_rank, min(panel.center, panel.outer))
    ordinary_radius = int(RADIUS * AREA_MESH)
    scale = panel.euler_factor * AREA_SCALE * SCALE
    price = scale / activated_area(other, RADIUS, schedule, panel=panel)[ordinary_radius]
    if fraction < 1:
        restricted = restricted_schedule(schedule, trim)
        restricted_price = scale / activated_area(other, RADIUS, restricted, panel=panel)[ordinary_radius]
        price += (1 - fraction)**2 * (restricted_price - price)
    old = price.__ceil__()
    whole = (curve_mesh / cutoff).__ceil__()
    upper = ceil_div(old * curves[rank][1][whole], SCALE)
    area_radii = [((LEVEL - Q(i, prefix_mesh)) * AREA_MESH / 2).__floor__()
                  for i in range(prefix_mesh + 1)]
    small_mark_mass = prod((hi / lo)**weight for lo, hi, weight in
                           zip(panel.breaks, panel.breaks[1:], panel.penalties)) <= 2**panel.mark_unit
    physical_cutoff = int(cutoff * prefix_mesh)
    assert physical_cutoff == cutoff * prefix_mesh
    radial_numerator = 3 * panel.euler_factor.numerator * AREA_MESH**3 * SCALE
    radial_denominator = panel.euler_factor.denominator

    @cache
    def best(prefix_floor, size, last):
        remain = rank - size
        prefix_ceil = prefix_floor + size
        u = curve_mesh * (prefix_mesh - prefix_ceil) // (last + 1)
        if remain <= 1 or u < remain * curve_mesh:
            return 0
        radius = area_radii[prefix_ceil]
        if radius <= 0:
            return 0
        past = 0
        rev = old * curves[remain][0][u] * prefix_mesh // (SCALE * (prefix_mesh - prefix_floor))
        # Without the radius restriction the mixed volume is at most
        # 2 exp(3 gamma) * primary * other * (last/prefix_mesh), when this
        # panel's activated mark mass is at most log 2.
        if not small_mark_mass or (
            2 * rev * last > SCALE * physical_cutoff
            and rev * radius**3 * radial_denominator > radial_numerator
        ):
            area_row = activated_area(other, Q(last, prefix_mesh), panel.schedule, panel=panel)
            forward_area = area_row[radius]
            if forward_area:
                fwd = (scale / forward_area).__ceil__()
                past = max(0, rev - fwd)
        if size < depth and remain > 2:
            # These children are disjoint choices for the next actual least prime.
            top = (prefix_mesh - prefix_ceil) // remain + 1
            refine = sum(best(prefix_floor + j, size + 1, j) // (j + 1)
                         for j in range(last + 1, top))
            past = max(past, refine)
        return past

    start = int(cutoff * prefix_mesh)
    gain = sum(best(j, 1, j) // (j + 1) for j in range(start, prefix_mesh // rank + 1))
    return Q(upper, SCALE), Q(gain, SCALE), Q(upper - gain, SCALE), Q(old, SCALE)


def cap_largest(rank, cap):
    """Bound the fixed-rank angular mass where all exponents are at most cap."""
    assert Q(1, rank) <= cap < Q(1, rank - 1)
    width = (rank * cap - 1) / (1 - (rank - 1) * cap)
    return width**(rank - 1) / factorial(rank - 1)**2


def report(label, value, *, upward):
    units = (value * SCALE).__ceil__() if upward else (value * SCALE).__floor__()
    print(label, units, "/", SCALE, flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--inflated", action="store_true", help="use the certified activation increase")
    mode.add_argument("--mixed", action="store_true", help="blend the unrestricted and restricted optimal coefficients")
    args = parser.parse_args()
    center_plan, outer_plan = (ORIGINAL, Q(1), 0), (ORIGINAL, Q(1), 0)
    if args.inflated:
        center_plan, outer_plan = (INFLATED_CENTER, Q(1), 0), (INFLATED_OUTER, Q(1), 0)
    if args.mixed:
        center_plan = MIXED_CENTER, Q(".55"), 7
        outer_plan = MIXED_OUTER, Q(".60"), 5
    check_euler()
    if args.inflated or args.mixed:
        verify_activation(OUTER, *center_plan)
        verify_activation(CENTER, *outer_plan)
    _, primary, _ = angular_penalty(16000)
    positive = small_center_lower()
    center_debit = retuned_center_fee(16000)
    mark_debit = forward_marks()
    report("small-center base lower", positive, upward=False)
    report("center cutoff restoration upper", center_debit, upward=True)
    report("real mark upper", mark_debit, upward=True)
    report("primary rank tail upper", primary, upward=True)
    center = rank_tail(CENTER, OUTER, 5, 1000, 4, *center_plan)
    report("center rank tail upper", center[2], upward=True)
    report("center prefix gain lower", center[1], upward=False)
    outer = rank_tail(OUTER, CENTER, 8, 1000, 5, *outer_plan)
    report("outer rank tail upper", outer[2], upward=True)
    report("outer prefix gain lower", outer[1], upward=False)
    net = positive - center_debit - mark_debit - primary - center[2] - outer[2]
    assert net > Q(".00184")
    report("net lower", net, upward=False)
    primary_rate = EULER_FACTOR * AREA_SCALE / area(RADIUS, CENTER, OUTER)[int(RADIUS * AREA_MESH)]
    largest_fee = ((primary_rate + center[3]) * cap_largest(4, Q(".263"))
                   + outer[3] * cap_largest(7, Q(".155")))
    assert net - largest_fee > Q(".001")
    report("three largest-factor restrictions upper", largest_fee, upward=True)
    report("net with largest-factor restrictions lower", net - largest_fee, upward=False)
    if args.mixed:
        stronger_fee = ((primary_rate + center[3]) * cap_largest(4, Q(".28"))
                        + outer[3] * cap_largest(7, Q(".16")))
        assert net - stronger_fee > Q(".001")
        report("stronger largest-factor restrictions upper", stronger_fee, upward=True)
        report("net with stronger largest-factor restrictions lower", net - stronger_fee, upward=False)


if __name__ == "__main__":
    main()
