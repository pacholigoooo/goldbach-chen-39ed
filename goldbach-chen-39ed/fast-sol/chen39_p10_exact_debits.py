"""Certify the sharpened Chen baseline and the new eleven-factor least band."""

from fractions import Fraction as Fr
from math import factorial

from chen39_p11_redteam import (
    SCALE,
    Bound,
    ceil_div,
    integrate_interval,
    log_interval,
    rational_interval,
)


def exactly_three_stock(upper):
    def integrand(left, right):
        log_range = Bound(log_interval(left - 1).lo, log_interval(right - 1).hi)
        return log_range * rational_interval(1 / right, 1 / left)

    return integrate_interval(Fr(2), upper, 8192, integrand)


def exact_four_mark_stock():
    a, b = Fr(1, 13), Fr(5, 42)
    edge = Fr(19, 40) - 2 * a

    def prefix(t):
        tail = (rational_interval(1) + log_interval(t / a)) * rational_interval(1 / t)
        return rational_interval(1 / a) - tail

    def integrand(left, right):
        prefix_mass = Bound(prefix(left).lo, prefix(right).hi)
        last_band = Bound(log_interval((edge - right) / b).lo, log_interval((edge - left) / b).hi)
        return (rational_interval(Fr(".5644")) * prefix_mass * last_band
                * rational_interval(1 / right, 1 / left))

    return integrate_interval(a, b, 8192, integrand)


def ten_factor_stock_upper():
    """Upper c_10(199) using the increasing numerator of the Cai recurrence."""
    grid = 512
    last_index = 199 * grid
    previous = [0] * grid + [SCALE] * (last_index + 1 - grid)
    for factors in range(2, 11):
        following = [0] * (last_index + 1)
        subtotal = 0
        for index in range(factors * grid + 1, last_index + 1):
            left = index - grid - 1
            subtotal += ceil_div(previous[left + 1], left)
            following[index] = subtotal
        previous = following
    return Fr(previous[-1], SCALE)


def nonnegative_tag_budget_lower():
    """Bound the ideal CRT cost of all nonnegative covers of a test domain."""
    scale, last = 10**12, 4490
    first_cell, end_cell = 51, 1000
    previous = [1] + [0] * last
    for count in range(10):
        following = [0] * (last + 1)
        for cell in range(first_cell, end_cell):
            # A whole cell [i/10000,(i+1)/10000] has reciprocal mass >= 1/(i+1).
            mass_lower = scale // (cell + 1)
            for partial in range(count * first_cell, min(count * (end_cell - 1), last - cell) + 1):
                following[partial + cell] += mass_lower * previous[partial]
        previous = following
    test_mass = Fr(sum(previous[1500:]), scale**10 * factorial(10))

    def exp_partial(x, terms):
        return sum(x**j / factorial(j) for j in range(terms + 1))

    assert exp_partial(Fr(3), 8) > Fr(1000, 51)
    assert exp_partial(Fr("1.21"), 8) > Fr(10, 3)
    assert exp_partial(Fr(2), 5) > Fr(100, 17)
    too_few_large = Fr("1.21")**10 / factorial(10) + 2 * Fr("1.21")**9 / factorial(9)
    assert test_mass - too_few_large > Fr(".01347")
    assert max(Fr(3)**j / factorial(j) for j in range(11)) == Fr(9, 2)

    log_two_lower = Fr(".6931471803")
    assert Fr(log_interval(Fr(2)).lo, SCALE) > log_two_lower
    gamma_upper = sum(Fr(1, j) for j in range(1, 129)) - 7 * log_two_lower
    assert gamma_upper < Fr(".5812")
    twice_gamma = Fr("1.1624")
    exp_upper = exp_partial(twice_gamma, 16) + twice_gamma**17 / factorial(17) / (1 - twice_gamma / 18)
    assert exp_upper < Fr("3.2")
    d1, d2 = Fr(".475") - Fr(1, 10**12), Fr(".025")
    test_cut = Fr(".0051")
    assert d1 * d2 * 13 / (4 * Fr("3.2") * test_cut) > Fr("2.36")
    return Fr("2.36") * (test_mass - too_few_large) / Fr(9, 2)


def switched_budget_lower(least_raw):
    """Use the raw P11 shape, then account for all of the sharper cuts."""
    for exponent, ratio in [(Fr("1.065"), Fr("2.9")), (Fr("1.224"), Fr("3.4")),
                            (Fr("5.3"), Fr(200))]:
        assert sum(exponent**j / factorial(j) for j in range(21)) > ratio
    many_small_raw = 11 * (Fr("1.065")**9 * Fr("5.3") / factorial(9)
                           + Fr("1.224")**10 / factorial(10))
    assert many_small_raw < Fr(".00031")
    assert least_raw < Fr(".02235")
    raw_remaining = Fr(".574") - Fr(".02235") - Fr(".00557") - Fr(".00031")
    assert raw_remaining > Fr(".545")
    return 4 * Fr(".094") * raw_remaining


def main():
    high_three = exactly_three_stock(Fr("2.145")) + exactly_three_stock(Fr("2.81"))
    exact_four = exact_four_mark_stock()
    assert Fr(high_three.hi, SCALE) < Fr(".11")
    assert Fr(exact_four.hi, SCALE) < Fr(".0484")
    print("S9+S10 raw stock upper", high_three.hi / SCALE)
    print("exact S12 stock upper", exact_four.hi / SCALE)

    direct = (3 * Fr("2.4287") + Fr("1.5343") + Fr(".2194") + Fr(".4427")
              - Fr("3.8071") - Fr("3.1119"))
    switched = Fr(".784") + Fr(".721") + Fr(".0094") + Fr(".0484") + 2 * Fr(".11")
    fourfold_net = direct - Fr("1.362") * switched - Fr(".424") * Fr(".257")
    assert fourfold_net == Fr(".0263584")
    assert fourfold_net - Fr(".000006") > Fr(".026")

    ten_factor_upper = ten_factor_stock_upper()
    assert ten_factor_upper < Fr("1.588")
    new_least = Fr(".00507")
    length_bound = 199 / (1 / new_least - 1) - 1
    least_raw = Fr("1.588") * length_bound
    assert Fr(".13") * least_raw < Fr(".00291")
    print("c10(199) upper", float(ten_factor_upper))
    print("least-band debit before errors", float(Fr(".13") * least_raw))

    old_cuts = Fr(".00133")
    max_two_cuts = Fr(".00075")
    small_factor_cuts = Fr(".00002")
    final_count = (Fr(".026") / 4 - Fr(1, 1024) - old_cuts - Fr(".00292")
                   - max_two_cuts - small_factor_cuts)
    assert final_count > Fr(1, 2000)
    print("fourfold net before errors", float(fourfold_net))
    print("count after quotient cap and all cuts", float(final_count))

    ideal_tag_budget = nonnegative_tag_budget_lower()
    assert ideal_tag_budget > Fr(".00706")
    print("ideal cost of a complete nonnegative tag cover exceeds", float(ideal_tag_budget))
    switch_budget = switched_budget_lower(least_raw)
    assert switch_budget > Fr(".2049")
    print("fourfold whole-layer Selberg budget exceeds", float(switch_budget))


if __name__ == "__main__":
    main()
