"""Exact bounds for the signed one- and two-prime terms of the three residuals."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, floor


ROUGH = Q(3, 40)
LEVEL = Q(247, 500)
MIN_LOG_SHARE = ROUGH / 3
MAX_LOG_SHARE = Q(167, 500)


def short_pair_count(rank, limit):
    """Half-integral cover of the graph of pairs above the physical limit."""
    budget = (3 - rank * ROUGH) / (limit - 2 * ROUGH)
    return min(
        comb(rank - ones, 2) - comb(halves, 2)
        for ones in range(rank + 1)
        for halves in range(rank - ones + 1)
        if ones + Q(halves, 2) <= budget
    )


def kernel(share, sign):
    distance = Q(1, 2) - share
    return distance**2 if sign == 1 else 2 * distance**3


def singleton_upper(rank, sign):
    """A convex maximum at fixed total share, with all primes included."""
    unassigned = 1 - rank * MIN_LOG_SHARE
    value = 0
    for _ in range(rank):
        extra = min(unassigned, MAX_LOG_SHARE - MIN_LOG_SHARE)
        value += kernel(MIN_LOG_SHARE + extra, sign)
        unassigned -= extra
    assert unassigned == 0
    return value


def signed_lower(rank, sign, limit=LEVEL):
    """Jensen on short pairs, retaining the minimum across all possible counts."""
    pairs = comb(rank, 2)
    minimum = short_pair_count(rank, limit)
    single = singleton_upper(rank, sign)
    scores = []
    for short in range(minimum, pairs + 1):
        # sum_{i<j}(x_i+x_j) = rank-1.  A long pair has share >limit/3.
        short_mass = rank - 1 - (pairs - short) * limit / 3
        if short_mass < 2 * MIN_LOG_SHARE * short:
            continue
        average = min(Q(2, rank), short_mass / short) if short else Q(0)
        scores.append(short * kernel(average, sign) - single)
    lower = min(scores)
    # The lower bound for the positive multiplier can be used at a positive score.
    assert lower > 0
    return minimum, Q(9, 2) * lower


def check_local_factors():
    product = Q(1)
    for h in range(11, 1001):
        worst = Q(6, (h - 3) * (h - 4))
        for j in range(3):
            extra = Q(3 * (2 - j), (h - 3) * (h - 4 - j))
            assert 0 <= extra <= worst < 1
            assert (3 + (h - 4 - j) * extra) / (h - 1 - j) == Q(3, h - 3)
            assert Q(h - 1 - j, h - 3) / Q(h - 4 - j, h - 6) == 1 - extra
        product *= 1 - worst
        assert product == Q(5, 12) * Q((h - 1) * (h - 2), (h - 4) * (h - 5))


def center_rank_fee():
    # Supplied outward bounds from the two independent bilinear certificates.
    center_five = Q(".086524656")
    both_companions_six = Q(".028966944")
    escaped_angles = Q(".001883954426") + Q(".001689381262")
    two_companion_axes = 2 * Q("1.002") * Q("1.280530543") * escaped_angles
    return center_five + both_companions_six + two_companion_axes


def center_five_angle_fee():
    small, large = Q(".155"), Q(".23")
    # In five dimensions the sorted slice has volume width^4/(4! 5!).
    lower_slice = (1 - 5 * small)**4 / (2880 * small**4 * (1 - 4 * small))
    upper_slice = (5 * large - 1)**4 / (2880 * large**4 * (1 - 4 * large))
    return Q("1.280530543") * (lower_slice + upper_slice)


def check_low_rank_graphs():
    checks = 0
    maximum_visible = {1: 0, 2: 1, 3: 3, 4: 4}
    for ranks in combinations_with_replacement(range(1, 5), 3):
        if not 4 <= sum(ranks) <= 6:
            continue
        visible_ranges = [range(maximum_visible[k] + 1) for k in ranks]
        for visible in product(*visible_ranges):
            vertices = [axis for axis, number in enumerate(visible) for _ in range(number)]
            edges = list(combinations(range(len(vertices)), 2))
            for bits in range(1 << len(edges)):
                allowed = [edge for index, edge in enumerate(edges) if bits & (1 << index)]
                internal = [e for e in allowed if vertices[e[0]] == vertices[e[1]]]
                # With all three small in a three-prime axis, no internal pair fits.
                if any(ranks[vertices[i]] == visible[vertices[i]] == 3 for i, _ in internal):
                    continue
                # If all four are small in a four-prime axis, complementary pairs cannot fit.
                if any(vertices[a[0]] == vertices[b[0]] and set(a).isdisjoint(b)
                       for a, b in combinations(internal, 2)):
                    continue
                for size in range(1, len(vertices) + 1):
                    for selected in combinations(range(len(vertices)), size):
                        assert sum(i in selected and j in selected for i, j in allowed) <= size
                checks += 1
    return checks

def main():
    check_local_factors()
    print("physical cutoff, rough cutoff, normalized one-prime upper", LEVEL, ROUGH, MAX_LOG_SHARE)
    print("rank, short pairs, sign + lower, sign - lower (lower units 1e-6)")
    attained = []
    for rank in range(13, 40):
        pairs, even = signed_lower(rank, 1)
        _, odd = signed_lower(rank, -1)
        attained.extend((even, odd))
        if rank <= 16 or rank == 39:
            print(rank, pairs, floor(10**6 * even), floor(10**6 * odd))
    certified = min(attained)
    assert certified > Q(2734, 10000)
    print("minimum over both kernels and ranks 13..39 (lower units 1e-6)", floor(10**6 * certified))
    print("low-prime singular-factor comparison", Q(5, 12), "to", 1)
    for rank_bound in (16, 39):
        for visible in range(rank_bound + 1):
            for edges in range(comb(visible, 2) + 1):
                assert 1 - visible + Q(2 * edges, rank_bound) <= int(visible == 0)
    print("low-rank feasible graph supersets checked", check_low_rank_graphs())
    fee = center_rank_fee()
    assert fee < Q(".124661435")
    assert Q(".132055041") - fee > Q(".007393606")
    print("designated center P5 with two companion tags, fee up, gap down (1e-9)",
          -floor(-10**9 * fee), floor(10**9 * (Q(".132055041") - fee)))
    both = fee + center_five_angle_fee()
    assert Q(".132055041") - both > Q(".001192777")
    assert Q(".131594137") - both > Q(".00073")
    print("also marking a rank-five center, fee up, gap down (1e-9)",
          -floor(-10**9 * both), floor(10**9 * (Q(".132055041") - both)))


if __name__ == "__main__":
    main()
