"""Directed rational bounds for the 39ed four-label right stock."""

from fractions import Fraction as Q
from itertools import combinations
from math import factorial

from chen39_odd_max_bands import selberg_multiplier_upper


GRID = 2000
SCALE = 10**20
STOP = 340
ONE = Q(1)
ROUGH = Q(".00507")
SMALL = Q(".0145")
MEDIUM = Q(".017")


def ceiling(x):
    return -(-x.numerator // x.denominator)


def trapezoid(f, left, right, pieces):
    """Majorize the integral of a convex f by rational trapezoids."""
    step = (right - left) / pieces
    return step * ((f(left) + f(right)) / 2
                   + sum(f(left + k * step) for k in range(1, pieces)))


def convolve(weights, histogram):
    result = [0] * (STOP + 1)
    for index, cell_mass in weights.items():
        for prefix_sum, previous_mass in enumerate(histogram[:STOP + 1 - index]):
            result[index + prefix_sum] += previous_mass * cell_mass
    return result


def histograms(weights, depth):
    result = [[1] + [0] * STOP]
    for _ in range(depth):
        result.append(convolve(weights, result[-1]))
    return result


def prefix_stocks():
    """Upper cell weights filtered by the two pre-existing small-factor cuts."""
    weights = {}
    for i in range(int(GRID * ROUGH), STOP + 1):
        left = max(ROUGH, Q(i, GRID))
        right = Q(i + 1, GRID)
        weights[i] = ceiling(SCALE * (right - left) * (1 / left + 1 / right) / 2)
    whole = histograms(weights, 10)
    small = histograms({i: w for i, w in weights.items() if i < GRID * SMALL}, 9)
    medium = histograms({i: w for i, w in weights.items() if i < GRID * MEDIUM}, 10)
    high = {i: w for i, w in weights.items() if i >= GRID * MEDIUM}
    one_high = convolve(high, small[9])

    # Prefix of length ten needs at least one entry > .017 and two > .0145.
    ten = [a - b - 10*c for a, b, c in zip(whole[10], medium[10], one_high)]
    # Prefix of length nine needs at least one entry > .0145.
    nine = [a - b for a, b in zip(whole[9], small[9])]
    assert min(ten) >= 0 and min(nine) >= 0
    return ten, nine


def maximum_stock(histogram, prefix_min, prefix_max):
    result = Q(0)
    for i, weight in enumerate(histogram):
        cell_min = max(prefix_min, Q(i, GRID))
        cell_max = min(prefix_max, Q(i + 10, GRID))
        if weight and cell_min < cell_max:
            result += Q(weight, SCALE**10) / (1 - cell_max)
    return result / factorial(10)


def pair_stock(histogram, prefix_min, prefix_max, second_min, second_max):
    result = Q(0)
    for i, weight in enumerate(histogram):
        cell_min = max(prefix_min, Q(i, GRID))
        cell_max = min(prefix_max, Q(i + 9, GRID))
        if not weight or cell_min >= cell_max:
            continue
        pair_sum_min = 1 - cell_max
        upper = min(second_max, (1 - cell_min) / 2)
        if second_min < upper:
            assert upper < pair_sum_min
            integrand = lambda w: 1 / (w * (pair_sum_min - w))
            result += Q(weight, SCALE**9) * trapezoid(integrand, second_min, upper, 4)
    return result / factorial(9)


def half_log_interval(ratio, terms=12):
    u = (ratio - 1) / (ratio + 1)
    base = sum(u ** (2*i+1) / (2*i+1) for i in range(terms))
    tail = u ** (2*terms+1) / ((2*terms+1) * (1-u*u))
    return base, base + tail


def true_cofactor_upper():
    margin_top = Q(".224")
    margin_bottom = Q(".144")
    midpoint = Q(".182")
    mean_sq = Q(".000268")
    constant = Q(".671")
    level = Q(".4749")
    log_lower, log_upper = (2*b for b in half_log_interval(margin_top / margin_bottom))
    assert Q(".44") < log_lower <= log_upper < Q(".442")
    span = margin_top - margin_bottom
    assert span / Q(".44") < midpoint
    assert span**2 / (4 * 6) + (midpoint - span / Q(".442"))**2 < mean_sq
    assert Q(".475") * Q("1.412") < constant
    assert level - Q(1, 4) - margin_top == Q(".0009")
    assert level + Q(".025") + Q(1, 10**13) < Q(".49995")
    assert margin_bottom > Q(1, 7)

    def reciprocal_level(a):
        center_gap = a - midpoint
        return 1 / center_gap + mean_sq / (center_gap**2 * (a - margin_top))

    endpoint = Q(1, 2)
    start = Q(1, 13)
    cells = 128
    step = (endpoint - start) / cells
    semiprime_sum = Q(0)
    for i in range(cells):
        left = start + i * step
        right = left + step
        semiprime_sum += step * reciprocal_level(level - right / 2) / (left * (1-right))
    stock = sum(Q(".442")**j / factorial(j + 1) for j in range(6, 10))
    return constant * (reciprocal_level(level) + semiprime_sum) * stock


def four_geometry_checks():
    a, b, c = Q(".1429"), Q(".3333"), Q(".3128")
    least = Q(".005")
    high8 = Q(".1634")
    high9 = Q(".1627")
    assert Q(1, 7) < a and b < Q(1, 3) and 2*a < b
    assert Q(7, 10)*b > a and 3*a/2 + Q(1, 9) < b
    assert 7*high8/8 > a and c + high8/8 < b and c + a/7 < b
    assert (7*high9 + least)/8 > a and c + high9/8 < b
    assert (7*Q(".162") + 2*least)/8 > a
    assert 1-Q(".8372") > high9
    assert (1-8*least)/3 + (1-3*c)/7 < b
    assert (6*Q(".1651") + 2*least)/7 > a
    assert 1-2*b-least < b and 5*b/6 > a

    # Strict interior profiles: one has seven small-mark labels and the
    # other passes the four-cover cuts but has no short mark at this level.
    profiled = tuple(map(Q, (
        ".012", ".0242", ".025", ".026", ".027", ".028", ".029",
        ".031", ".136", ".25", ".4118",
    )))
    blocked = tuple(map(Q, (
        ".006", ".0065", ".007", ".0075", ".008", ".0085", ".009",
        ".0095", ".3115", ".313", ".3135",
    )))
    for profile in (profiled, blocked):
        assert len(profile) == 11 and sum(profile) == 1
        assert strictly_increasing(profile)
        assert ROUGH < profile[0] < Q(1, 22)
        assert Q(".159") < profile[-1] < Q(".838")
        assert profile[8] > SMALL and profile[9] > MEDIUM
        assert profile[-2] + profile[-1] < Q(".83")
        assert profile[-1] > Q(".32") or profile[-2] > Q(".14")
        assert profile[-1] > Q(".17")
        assert all(not Q(".16") <= x <= Q(".19") for x in profile)
    marked = [x for x in profiled if Q(".024") < x < Q(".224")/6]
    assert len(marked) == 7
    assert all(a < sum(group) < Q(".224") for group in combinations(marked, 6))
    sums = [sum(group) for j in range(1, 12) for group in combinations(blocked, j)]
    assert sum(a < s <= b for s in sums) >= 4
    assert all(not a < s < Q(".3115") for s in sums)


def strictly_increasing(values):
    return all(a < b for a, b in zip(values, values[1:]))


def main():
    four_geometry_checks()
    ten, nine = prefix_stocks()
    mult = Q(".13")
    assert Q("1.001")*selberg_multiplier_upper() < mult

    original = (
        maximum_stock(ten, Q(".15"), Q(".17")),
        pair_stock(nine, Q(0), Q(".17"), Q(".312"), Q(".330")),
        pair_stock(nine, Q(".16"), Q(".17"), Q(".330"), Q(".5")),
    )
    refined = (
        maximum_stock(ten, Q(".15"), Q(".162")),
        pair_stock(nine, Q(0), Q(".1628"), Q(".3128"), Q(".330")),
        pair_stock(nine, Q(".16"), Q(".1628"), Q(".330"), Q(".3333")),
        pair_stock(nine, Q(".16"), Q(".1651"), Q(".3333"), Q(".5")),
    )
    assert mult * sum(original) < Q(".00016007") < Q(".000161")
    assert mult * sum(refined) < Q(".00010412") < Q(".000105")
    for label, stocks in (("original", original), ("refined", refined)):
        print(f"{label} marginal stocks: ", ", ".join(f"{float(a):.10f}" for a in stocks))
        print(f"{label} margin before o(1): {float(mult * sum(stocks)):.10f} M")

    cofactor_cost = true_cofactor_upper()
    assert cofactor_cost < Q(".000029")
    print(f"true-cofactor union before o(1): {float(cofactor_cost):.10f} M")

    before = Q(".0083") - Q(1, 1024) - sum(map(Q, (
        ".00133", ".00292", ".00075", ".00002", ".00077",
    )))
    assert before == Q(".0015334375")
    assert before - Q(".000161") == Q(".0013724375")
    assert before - Q(".000161") - Q(".000029") == Q(".0013434375")
    assert before - Q(".000105") - Q(".000029") == Q(".0013994375")
    for label, stocks in (("original", original), ("refined", refined)):
        print(f"{label} remaining before o(1): "
              f"{float(before - mult * sum(stocks) - cofactor_cost):.10f} M")


if __name__ == "__main__":
    main()
