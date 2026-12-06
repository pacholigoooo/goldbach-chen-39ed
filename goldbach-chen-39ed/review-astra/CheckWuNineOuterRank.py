"""Exact harmonic upper sum for the outer companion in the nine-factor row."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, prod


def ceiling(value):
    return -(-value.numerator // value.denominator)


def log_on_unit_interval_upper(value):
    """Rational upper bound for log(value) on [1, 2]."""
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    term = z
    partial = Q(0)
    for odd in range(1, 52, 2):
        partial += term / odd
        term *= z * z
    return 2 * (partial + term / (53 * (1 - z * z)))


def log_upper(value):
    assert value >= 1
    power = 0
    while value > 2:
        value /= 2
        power += 1
    return power * log_on_unit_interval_upper(Q(2)) + log_on_unit_interval_upper(value)


def harmonic_row(order, bins, level, cutoff):
    """Integer upper masses for the sum of the downward-rounded prime coordinates."""
    scale = 10**15
    mass = [ceiling(scale * log_upper(level / (bins * cutoff)))]
    mass.extend(ceiling(scale * log_upper(Q(i + 1, i))) for i in range(1, bins))
    row = [1] + [0] * (bins - 1)
    for _ in range(order):
        row = [
            sum(row[s - i] * mass[i] for i in range(s + 1))
            for s in range(bins)
        ]
    return row, scale**order


def hinge_mass_upper(order, bins, level, cutoff):
    row, denominator = harmonic_row(order, bins, level, cutoff)
    return Q(sum(value * (bins - s) for s, value in enumerate(row)), bins * denominator)


def linear_upper(level, rough):
    s = level / rough
    if s < 3:
        return Q("3.564") / s
    for bottom, bound in ((7, "1.001"), (6, "1.005"), (5, "1.03")):
        if s >= bottom:
            return Q(bound)
    return Q("1.188")


def remaining_level_price(available):
    candidates = []
    for slot in range(1, 250):
        v_level = available * slot / 250
        t_level = available - v_level
        candidates.append(
            linear_upper(v_level, Q(".072")) * linear_upper(t_level, Q(".0084"))
        )
    return ceiling(10**6 * Q("1.004") * min(candidates))


def moving_fee(rank, order, bins, level, cutoff):
    row, denominator = harmonic_row(order, bins, level, cutoff)
    weighted = 0
    for s, mass in enumerate(row):
        marked_level = min(level, level * (s + order) / bins)
        price = remaining_level_price(Q(".49985") - marked_level)
        weighted += mass * (bins - s) * price
    visible = 1 - Q(order, rank) / level
    assert visible > 0
    return Q(weighted, denominator * 10**6 * bins) / (
        visible * prod(range(rank - order + 1, rank + 1))
    )


@lru_cache(maxsize=4)
def inverse_tail_by_rank(cutoff, bins, last_draw):
    """Compute all nested true prime-product tails from one convolution."""
    scale = 10**16
    prime_bin = [ceiling(scale * log_upper(1 / (bins * cutoff)))]
    prime_bin.extend(ceiling(scale * log_upper(Q(i + 1, i))) for i in range(1, bins))
    row = [scale] + [0] * bins
    draw_mass = [scale]
    for draw in range(1, last_draw + 1):
        next_row = []
        for s in range(bins + 1):
            value = sum(
                row[s - i] * prime_bin[i] for i in range(min(s + 1, bins))
            )
            next_row.append((value + draw * scale - 1) // (draw * scale))
        row = next_row
        draw_mass.append(sum(row))
    mean = Q(19)
    assert log_upper(1 / cutoff) < mean
    omitted = mean**(last_draw + 1) / factorial(last_draw + 1)
    omitted /= 1 - mean / (last_draw + 2)
    tails = [Q(0)] * (last_draw + 2)
    running = 0
    for draw in range(last_draw, -1, -1):
        running += draw_mass[draw]
        tails[draw + 1] = cutoff * (Q(running, scale) + omitted)
    return tails


def inverse_tail(cutoff, bins, first_rank, last_draw=96):
    """Bound omega times the true prime-product angle for ranks >= first_rank."""
    return inverse_tail_by_rank(cutoff, bins, last_draw)[first_rank]


def additional_pair_credit():
    """A lower sum for short/middle marks excluded by the old product cap."""
    scale = 10**16
    unit = 10**6
    a, split, end = 72000, 116000, 256000
    side, rough, level = 32000, 8400, 491500
    old_cap, ordinary = 327990, 499980
    gamma_lo, gamma_hi = Q("1.78107241"), Q("1.78107242")

    @lru_cache(maxsize=None)
    def log_range(num, den):
        assert 1 <= Q(num, den) <= 4
        upper = log_upper(Q(num, den))
        # There are at most two range reductions, with z <= 1/3 each.
        # The total omitted positive series is < 10^-24.
        lower = max(0, (scale * (upper - Q(1, 10**24))).__floor__())
        return Q(lower, scale), Q(ceiling(scale * upper), scale)

    cells = 300
    width = Q(side - 3 * rough, cells * rough)
    integral = 0
    for i in range(1, cells + 1):
        u = 1 + i * width
        integral += width * log_range(u.numerator, u.denominator)[1] / (u + 1)
    side_upper = 2 * gamma_hi * rough / side * (1 + integral)
    side_lower = 2 * gamma_lo * rough / side * log_range(side - rough, rough)[0]

    @lru_cache(maxsize=None)
    def vector_lower(room):
        if room <= 2 * a:
            return 0
        assert room < 3 * a
        large = 2 * gamma_hi * a / room
        small = 2 * gamma_lo * a / room * log_range(room - a, a)[0]
        return small * side_upper + large * (side_lower - side_upper)

    step = 250
    positive, credit = 0, 0
    for x in range(a, split, step):
        x_hi = min(x + step, split)
        mass_x = log_range(x_hi, x)[0]
        shape = unit * (Q(1, a) - (1 + log_range(x_hi, a)[0]) / x_hi)
        reverse = shape * 2 * gamma_hi * a / (ordinary - 2 * rough) * Q(4, 7)
        offset = max(0, old_cap - x - split)
        first_y = split + ((offset + step - 1) // step) * step
        for y in range(first_y, min(end, level - x_hi - 2 * a), step):
            y_hi = min(y + step, end)
            net = vector_lower(level - x_hi - y_hi) - reverse
            if net > 0:
                positive += 1
                cell = mass_x * log_range(y_hi, y)[0] * net / 4
                credit += (scale * cell).__floor__()
    return positive, Q(credit, scale)



def dickman_integer_upper(argument, mesh=1000):
    """Integrate the decreasing density in u*rho(u)=int_(u-1)^u rho(v) dv."""
    scale = 10**16
    values = [scale] * (mesh + 1)
    area = mesh * scale
    for index in range(mesh + 1, mesh * argument + 1):
        upper = (area + index - 1) // index
        values.append(upper)
        area += upper - values[index - mesh]
    return Q(values[-1], scale)



def check():
    delta = Q(1, 10**7)
    cutoff = delta / 12
    rough_v, rough_t = Q(".072"), Q(".0084")
    level, v_level, t_level = Q(".421"), Q(".053"), Q(".0256")
    assert level + v_level + t_level + delta < Q(".4999")
    euler_exp_upper = Q("1.782")
    # The t-side linear upper F is decreasing and its parameter exceeds 3.
    assert t_level >= 3 * rough_t
    assert 2 * euler_exp_upper * rough_v / v_level * (2 * euler_exp_upper / 3) < Q("5.8")
    # Extra room in 5.85 covers the fixed-precision low and outer upper weights.
    assert 2 * euler_exp_upper / (12 * factorial(11)) < Q(8, 10**9)
    assert (2 * euler_exp_upper / Q("2.5"))**2 < Q("2.04")

    refund = Q("2.1") * Q(9, 10**9)
    rounding_unit = 10**15
    rows = [
        (45, 17, Q(".000085119669758"), Q(".000010")),
        (50, 19, Q(".000003016262670"), Q(".0000008")),
        (49, 19, Q(".000007004825334"), Q(".0000027")),
    ]
    for rank, order, head, target in rows:
        mass = hinge_mass_upper(order, 192, level, cutoff)
        visible = 1 - Q(order, rank) / level
        assert visible > 0
        fee = Q("5.85") * mass / (visible * prod(range(rank - order + 1, rank + 1)))
        balance = head - fee - refund
        assert balance > target
        print("bad rank", rank, "order", order, "visible proportion", visible)
        print("rank fee, upward", ceiling(fee * rounding_unit), "/", rounding_unit)
        print("net, downward", (balance * rounding_unit).__floor__(), "/", rounding_unit)
    print("outer cutoff", cutoff, "single sieve error", refund)

    rank, order, level = 42, 17, Q(".470")
    fee = moving_fee(rank, order, 512, level, cutoff)
    balance = Q(".000085119669758") - refund - fee
    assert balance > Q(".00001")
    print("variable residual level, bad rank", rank, "order", order)
    print("rank fee, upward", ceiling(fee * rounding_unit), "/", rounding_unit)
    print("net, downward", (balance * rounding_unit).__floor__(), "/", rounding_unit)

    radius, t_level = Q(".2299"), Q(".0400")
    assert 2 * radius + t_level < Q(".4999")
    assert (1 - rough_v / radius)**2 < Q(".49999998")
    assert (1 - Q(".116") / radius)**2 < Q(".2928932")
    inverse_cost = 2 * euler_exp_upper**2 * rough_v / radius**2
    inverse_cost *= linear_upper(t_level, rough_t)
    assert inverse_cost < Q("10.31")
    for rank, head, target in [
        (39, Q(".000085119669758"), Q(".000010")),
        (44, Q(".000003016262670"), Q(".000001")),
        (43, Q(".000007004825334"), Q(".000001")),
    ]:
        fee = Q("10.31") * inverse_tail(cutoff, 256, rank)
        balance = head - refund - fee
        assert balance > target
        print("switched true outer, bad rank", rank)
        print("rank fee, upward", ceiling(fee * rounding_unit), "/", rounding_unit)
        print("net, downward", (balance * rounding_unit).__floor__(), "/", rounding_unit)


    delta = Q(7, 10**7)
    cutoff = delta / 8
    assert 40 * delta < Q(30, 10**6)
    assert dickman_integer_upper(7) < Q(".00000105")
    assert 2 * euler_exp_upper * dickman_integer_upper(7) / 8 < Q(".00000049")
    refund = Q("2.1") * Q(".0000005")
    r, t_level = Q(".2331"), Q(".0336")
    assert t_level == 4 * rough_t and 2 * r + t_level < Q(".4999")
    assert (1 - rough_v / r)**2 < Q(".49999998")
    assert (1 - Q(".116") / r)**2 < Q(".2928932")
    # On 0 <= x <= 1, log(1+x) <= 3x/(3+x).
    # Use log(3/2) >= 2/5 + 2/(3*5^3) + 2/(5*5^5).
    log_three_halves_low = 2 * sum(Q(1, i * 5**i) for i in (1, 3, 5))
    integral_upper = 9 * log_upper(Q(4, 3)) - 6 * log_three_halves_low
    assert euler_exp_upper / 2 * (1 + integral_upper) < Q("1.04")
    assert 2 * euler_exp_upper**2 * rough_v / r**2 * Q("1.04") < Q("8.76")
    for rank, head, target in [
        (35, Q(".000085119669758"), Q(".000001")),
        (40, Q(".000003016262670"), Q(".0000001")),
        (39, Q(".000007004825334"), Q(".0000001")),
    ]:
        fee = Q("8.76") * inverse_tail(cutoff, 512, rank)
        balance = head - refund - fee
        assert balance > target
        print("larger shallow slot, cutoff", cutoff, "bad rank", rank)
        print("rank fee, upward", ceiling(fee * rounding_unit), "/", rounding_unit)
        print("net, downward", (balance * rounding_unit).__floor__(), "/", rounding_unit)

    boxes, added = additional_pair_credit()
    assert added > Q(".00032213") and boxes == 3846
    delta = Q(74, 10**8)
    cutoff = delta / 7
    assert 40 * delta < Q(30, 10**6)
    refund = Q("2.1") * 2 * euler_exp_upper * dickman_integer_upper(6) / 7
    print("short/middle boxes and rounded-down credit", boxes, added)
    for rank, head, target in [
        (33, Q(".000085119669758"), Q(".00003")),
        (34, Q(".000003016262670"), Q(".00014")),
        (34, Q(".000007004825334"), Q(".00014")),
    ]:
        fee = Q("8.76") * inverse_tail(cutoff, 512, rank)
        balance = head + added - refund - fee
        assert balance > target
        print("extra tagged pairs, cutoff", cutoff, "first excluded rank", rank)
        print("rank fee, upward", ceiling(fee * rounding_unit), "/", rounding_unit)
        print("sieve fee, upward", ceiling(refund * rounding_unit), "/", rounding_unit)
        print("net, downward", (balance * rounding_unit).__floor__(), "/", rounding_unit)

    # All shifts here are expressed in exponents, with the cap measured before
    # the outer denominator is added.  The original forward certificate uses
    # tolerances 150, 3000, and 30 in units of one millionth.
    micro = Q(1, 10**6)
    delta = Q("0.0000178")
    move, lower_nu, margin = 100 * micro, 28 * micro, 30 * micro
    assert move < 150 * micro and lower_nu < margin
    assert Q(".333434") - lower_nu > Q(1, 3)
    assert 5 * delta + 2 * lower_nu < 2 * move
    assert 3 * delta / 2 + lower_nu < move
    assert 22 * delta + 3 * lower_nu < 12 * move
    assert 40 * delta + 5 * lower_nu < 24 * move
    assert 3 * delta < 2 * margin + 3 * lower_nu
    assert 4 * delta < margin + 3 * lower_nu / 2
    assert 7 * delta < 4 * margin + 6 * lower_nu
    assert Q(".49998") + delta < Q(".5")

    cutoff = delta / 7
    radius = Q(".2499")
    for mark, bound in [(rough_v, Q(".4999")), (Q(".116"), Q(".2928"))]:
        numerator = (radius - mark - rough_t) ** 2 + rough_t**2 / 2
        assert numerator < bound * (radius - rough_t) ** 2
    mixed_price = Q("7.841")
    assert 2 * euler_exp_upper**2 * rough_v / (radius - rough_t)**2 < mixed_price
    shape_1 = Q(".000003016262670")
    shape_2 = Q(".000007004825334")
    for rank, head, target in [
        (30, Q(".000085119669758"), Q(".000008")),
        (28, Q(".000085119669758") + added, Q(".00005")),
        (29, shape_1 + added, Q(".00015")),
        (29, shape_2 + added, Q(".00015")),
    ]:
        fee = mixed_price * inverse_tail(cutoff, 512, rank)
        balance = head - refund - fee
        assert balance > target
        print("reallocated Type II slots, cutoff", cutoff, "first excluded rank", rank)
        print("switched rank fee, upward", ceiling(fee * rounding_unit), "/", rounding_unit)
        print("combined net, downward", (balance * rounding_unit).__floor__(), "/", rounding_unit)



if __name__ == "__main__":
    check()
