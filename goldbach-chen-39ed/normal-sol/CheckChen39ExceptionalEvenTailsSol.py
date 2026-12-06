"""Exact upper tails and Selberg rates for two strong-real-zero branches."""

from array import array
from fractions import Fraction as Q
from math import factorial


SCALE = 10**12
MESH = 8000
V_ROUGH = Q(".104")
T_ROUGH = Q(".043")
V_LEVEL = Q(".33498")
T_LEVEL = Q(".165")
RADIUS = (V_LEVEL + T_LEVEL) / 2
WRONG_SIGN = Q(".00101")
EULER_LO = Q("1.7810724175")
EULER_HI = Q("1.7810724185")


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def upper(value):
    return ceil_div(value.numerator * SCALE, value.denominator)


def lower(value):
    return (value.numerator * SCALE) // value.denominator


def ceil(value):
    return ceil_div(value.numerator, value.denominator)


def log_bounds(value):
    """Positive series for log(value), with a geometric tail bound."""
    ratio = (value - 1) / (value + 1)
    assert 0 <= ratio < 1
    power = ratio
    log_lo = Q(0)
    for degree in range(1, 48, 2):
        log_lo += 2 * power / degree
        power *= ratio**2
    return log_lo, log_lo + 2 * power / (49 * (1 - ratio**2))


def linear_bounds(s):
    assert 3 <= s <= 5
    # Above 4, the same explicit lower term remains valid because
    # F(t)>=2e^gamma/t on the extra interval.
    f_lower = 2 * EULER_LO * log_bounds(s - 1)[0] / s
    count = 64
    width = (s - 3) / count
    upper_integrand = 0
    for index in range(1, count + 1):
        t = 2 + index * width
        upper_integrand += upper(2 * EULER_HI * log_bounds(t - 1)[1] / t)
    upper_f = (2 * EULER_HI + width * Q(upper_integrand, SCALE)) / s
    return Q(lower(f_lower), SCALE), Q(upper(upper_f), SCALE)


def rank_tails(specifications, mesh=MESH, rank_cap=None):
    limits = [ceil(mesh / rough) for rough, _, _ in specifications]
    end = max(limits)
    previous = array("Q", [0]) * mesh + array("Q", [SCALE]) * (end - mesh + 1)
    result = [0] * len(specifications)
    last_rank = end // mesh if rank_cap is None else rank_cap
    for rank in range(2, last_rank + 1):
        current = array("Q", [0]) * (end + 1)
        cumulative = 0
        for index in range(rank * mesh + 1, end + 1):
            cumulative += ceil_div(previous[index - mesh], index - mesh - 1)
            current[index] = cumulative
        for index, (_, least_rank, parity) in enumerate(specifications):
            if rank >= least_rank and rank % 2 == parity:
                result[index] += current[limits[index]]
        previous = current
    omission = Q(0)
    if rank_cap is not None:
        # All ranks k contribute <= (log(1/rough))^(k-1)/(k-1)!.
        # Here log(1/rough)<6 and the omitted series is geometrically bounded.
        assert rank_cap >= 30 and all(1 / rough < 300 for rough, _, _ in specifications)
        omission = Q(6**rank_cap, factorial(rank_cap)) / (1 - Q(6, rank_cap + 1))
    return [Q(tail, SCALE) + omission for tail in result]


def dickman_low(count, mesh):
    low = array("Q", [SCALE]) * (mesh + 1)
    high = array("Q", [SCALE]) * (mesh + 1)
    for index in range(mesh + 1, count + 1):
        low.append(max(0, low[-1] - ceil_div(high[index - mesh - 1], index - 1)))
        high.append(high[-1] - low[index - mesh] // index)
    return low


def selberg_rate(other_cutoff):
    """Use the lower Dickman staircase in the actual truncated right axis."""
    end = RADIUS * MESH / other_cutoff
    count = end.numerator // end.denominator
    low = dickman_low(count, MESH)
    # The integral is of (R-x) rho(x/other_cutoff) from 0 to R.
    # Discard the final partial cell and use the right end in both factors.
    denominator = end.denominator
    staircase = sum(
        low[index] * (end.numerator - index * denominator)
        for index in range(1, count + 1)
    )
    area = Q(staircase, denominator * SCALE) * (other_cutoff / MESH)**2
    return Q(upper(EULER_HI**2 * V_ROUGH * T_ROUGH / area), SCALE)


def two_truncated_area(first, second):
    """Three-dimensional Selberg support with one free and two truncated axes."""
    grid = 100_000
    limit = int(RADIUS * grid)
    assert RADIUS * grid == limit
    rho = dickman_low(ceil(RADIUS * MESH / min(first, second)), MESH)

    def cells(cutoff):
        step = MESH / (grid * cutoff)
        return [0] + [rho[ceil(i * step)] for i in range(1, limit + 1)]

    second_cells = cells(second)
    masses, first_moments = [0], [0]
    for index in range(1, limit + 1):
        weight = second_cells[index]
        masses.append(masses[-1] + weight)
        first_moments.append(first_moments[-1] + index * weight)
    total = sum(
        weight * ((limit - index) * masses[limit - index] - first_moments[limit - index])
        for index, weight in enumerate(cells(first))
    )
    return Q(total, SCALE**2 * grid**3)


def even_tail_certificate():
    fv, Fv = linear_bounds(V_LEVEL / V_ROUGH)
    ft, Ft = linear_bounds(T_LEVEL / T_ROUGH)
    lower_head = fv * Ft + Fv * ft - Fv * Ft
    v_angle, t_angle = rank_tails(((V_ROUGH, 4, 0), (T_ROUGH, 6, 0)))
    v_rate, t_rate = selberg_rate(T_ROUGH), selberg_rate(V_ROUGH)
    # All wrong-color ranks have total angle <=1/rough. The both-even
    # branch otherwise allows v rank 2 and t rank 2 or 4.
    b = Q(".31")
    small_largest_t = (4 * b - 1)**3 / (144 * (1 - 3 * b) * b**3)
    fees = {
        "v_even_rank_ge_4": upper(v_rate * v_angle),
        "t_even_rank_ge_6": upper(t_rate * t_angle),
        "wrong_color": upper(WRONG_SIGN * (v_rate / V_ROUGH + t_rate / T_ROUGH)),
        "t_rank_4_largest_le_031": upper(t_rate * small_largest_t),
    }
    net = lower(lower_head) - sum(fees.values())
    assert net > 60_000_000_000
    return {
        "scale": SCALE,
        "head_lower": lower(lower_head),
        "v_angle_upper": upper(v_angle),
        "t_angle_upper": upper(t_angle),
        "v_rate_upper": upper(v_rate),
        "t_rate_upper": upper(t_rate),
        "fees_upper": fees,
        "net_lower": net,
    }


def double_prime_certificate():
    rough = Q(".18")
    s = (V_LEVEL + T_LEVEL) / rough
    assert 2 < s < 3
    head = lower(2 * EULER_LO * log_bounds(s - 1)[0] / s)
    angle, = rank_tails(((rough, 3, 1),))
    rate = EULER_HI * rough / RADIUS
    odd_charge = upper(rate * angle)
    wrong_color = upper(rate * WRONG_SIGN / rough)
    net = head - odd_charge - wrong_color
    assert net > 12_000_000_000
    return {
        "scale": SCALE,
        "head_lower": head,
        "odd_angle_upper": upper(angle),
        "odd_charge_upper": odd_charge,
        "wrong_color_charge_upper": wrong_color,
        "net_lower": net,
    }


def three_color_terms(roughness, levels, angles):
    companion, center, outer = roughness
    lv, lt, lu = levels
    assert lv + lt + lu == 2 * RADIUS
    fv, Fv = linear_bounds(lv / companion)
    ft, Ft = linear_bounds(lt / center)
    fu, Fu = linear_bounds(lu / outer)
    head = lower(fv * Ft * Fu + Fv * ft * Fu + Fv * Ft * fu - 2 * Fv * Ft * Fu)
    scale = EULER_HI**3 * companion * center * outer
    rates = tuple(
        Q(upper(scale / two_truncated_area(a, b)), SCALE)
        for a, b in ((center, outer), (companion, outer), (companion, center))
    )
    charges = tuple(upper(rate * angle) for rate, angle in zip(rates, angles))
    wrong_cost = upper(Q(".000006") * sum(rate / cutoff for rate, cutoff in
                        zip(rates, (companion, center, outer))))
    return head, rates, charges, wrong_cost


def three_color_certificate():
    companion, center, outer = Q(".0991"), Q(".0419"), Q(".0036")
    v_angle, t_angle = rank_tails(((companion, 4, 0), (center, 6, 0)))
    u_even, u_odd = rank_tails(((outer, 12, 0), (outer, 13, 1)), mesh=3000, rank_cap=30)
    head, rates, charges, wrong_cost = three_color_terms(
        (companion, center, outer),
        (Q(".32278"), Q(".160"), Q(".0172")),
        (v_angle, t_angle, max(u_even, u_odd)),
    )
    b = Q(".30")
    assert 1 - 3 * b > center
    small_largest = upper(rates[1] * (4 * b - 1)**3 / (144 * (1 - 3 * b) * b**3))
    net = head - sum(charges) - wrong_cost - small_largest
    assert net > 2_000_000_000, net
    return {
        "scale": SCALE,
        "head_lower": head,
        "rates_upper": [upper(rate) for rate in rates],
        "v_even_ge_4_t_even_ge_6_u_bad_matching_color_charges_upper": charges,
        "u_even_ge_12_angle_upper": upper(u_even),
        "u_odd_ge_13_angle_upper": upper(u_odd),
        "wrong_color_charge_upper": wrong_cost,
        "t_rank_4_largest_le_030_upper": small_largest,
        "net_lower": net,
    }


def small_largest_angle(rank, cutoff, largest):
    deficit = rank * largest - 1
    assert deficit > 0 and rank * cutoff < 1
    full, remainder = divmod(deficit, largest - cutoff)
    product_lower = cutoff**full * (largest - remainder) * largest**(rank - full - 1)
    return deficit**(rank - 1) / (factorial(rank) * factorial(rank - 1) * product_lower)


def odd_center_and_outer_certificate():
    companion, center, outer = Q(".102"), Q(".028"), Q(".0122")
    angles = rank_tails(((companion, 4, 0), (center, 7, 1), (outer, 9, 1)), mesh=4000)
    head, rates, charges, wrong_cost = three_color_terms(
        (companion, center, outer), (Q(".33198"), Q(".114"), Q(".054")), angles
    )
    center_shape = upper(rates[1] * small_largest_angle(5, center, Q(".28")))
    outer_shape = upper(rates[2] * small_largest_angle(7, outer, Q(".20")))
    net = head - sum(charges) - wrong_cost - center_shape - outer_shape
    assert net > 30_000_000_000, net
    return {
        "scale": SCALE,
        "head_lower": head,
        "rates_upper": [upper(rate) for rate in rates],
        "v_even_ge_4_t_odd_ge_7_u_odd_ge_9_charges_upper": charges,
        "wrong_color_charge_upper": wrong_cost,
        "t_rank_5_largest_le_028_upper": center_shape,
        "u_rank_7_largest_le_020_upper": outer_shape,
        "net_lower": net,
    }


if __name__ == "__main__":
    print({"chen_and_p4": even_tail_certificate(),
           "double_prime": double_prime_certificate(),
           "three_colors": three_color_certificate(),
           "odd_center_and_outer": odd_center_and_outer_certificate()})
