"""Exact numerical margins for the fixed-right short-window conductor estimates."""

import argparse
from fractions import Fraction as Q
from math import comb, factorial


def check(trimmed=False):
    if trimmed:
        theta, level, least = map(Q, (".96022", ".47016", ".074563"))
        last_prime, thin_box, band = map(Q, (".09955", ".0997", ".292"))
        min_length, wu_margin = Q(".0347"), Q(".00011704")
    else:
        theta, level, least = map(Q, (".9604", ".47022", ".074540"))
        last_prime, thin_box, band = map(Q, (".0991", ".0992", ".288"))
        min_length, wu_margin = Q(".0345"), Q(".00024932")
    conductor_cut = Q(".001")
    wheel_exponent = Q(".000001")
    mesh_slack = Q(1, 10**7)
    max_rank = 13

    total_level = level + wheel_exponent
    assert 3 * (2 * total_level + 1 - theta + mesh_slack) < 2 * (1 + total_level)
    assert 1 - (1 - theta) / last_prime > Q(".6002")
    assert conductor_cut < last_prime * (Q(".6002") - Q(1, 2))
    assert 10 * thin_box < 1 < 14 * least
    assert 1 - theta + 2 * max_rank * mesh_slack + 2 * mesh_slack < 2 * (theta - 2 * total_level)
    assert (1 + 40) * mesh_slack < conductor_cut

    # A finite Taylor lower bound on exp(band) controls the harmonic sum.
    assert sum(band**j / factorial(j) for j in range(4)) > thin_box / least
    harmonic_tail = sum(comb(j, 4) * band ** (j - 1) / factorial(j - 1)
                        for j in range(11, max_rank + 1))
    # 100 safely covers the dimension-two Selberg constant after window rescaling.
    assert theta - 1 + least - wheel_exponent > min_length
    pair_cost = 100 * harmonic_tail / min_length**2
    assert pair_cost < Q(".000037" if trimmed else ".000032")
    assert wu_margin / 2 - pair_cost > Q(".000021" if trimmed else ".00009")
    print("forward density slack", float(2 * (1 + level) - 3 * (2 * level + 1 - theta)))
    print("switched level slack", float(2 * (theta - 2 * level) - (1 - theta)))
    print("with the growing wheel", float(2 * (1 + total_level) - 3 * (2 * total_level + 1 - theta)))
    print("omitted four-label mass upper", float(pair_cost))
    print("smoothed full Chen margin lower", float(wu_margin / 2 - pair_cost))


def check_four_blocks(split_triple=False):
    if split_triple:
        theta, forward, triple, five = map(Q, (".95525", ".47016", ".47016", ".47016"))
        least = Q(".0745")
    else:
        theta, forward, triple, five = map(Q, (".95650", ".470994", ".467369", ".472806"))
        least = Q(".0732")
    wheel, low, e = map(Q, (".000001", ".001", ".00000001"))
    time = 1 - theta + e
    longest = Q(".29")
    max_shortened = 1 - longest + max(0, (forward + wheel + time - longest) * Q("1.01"))
    assert max_shortened < Q(".94") and 2 * (forward + wheel) + time < Q(".99")
    assert 1 - 3 * (longest + Q(".02")) > Q(".06")
    assert 100 * Q(".02") > 1 and 202 * e < low

    for count, level in ((4, forward), (4 if split_triple else 3, triple), (5, five)):
        gap = (count - 1) * (theta - 2 * (level + wheel)) - (1 - theta)
        assert gap > (2 * 13 + 2) * e
        print(count, "blocks: high-conductor slack", float(gap))

    last_length = least + theta - 1
    assert last_length > Q(".0296") and least > low
    prime_mean_gap = Q(5, 6) * least + theta - 1 - 2 * low
    assert prime_mean_gap > Q(".015")
    print("two last factors: low-modulus mean slack", float(prime_mean_gap))
    print("long integer factor: new product exponent at most", float(max_shortened))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--trimmed", action="store_true", help="use the truncated two-label Wu weight")
    mode.add_argument("--four-blocks", action="store_true", help="use the prime decomposition and the two-factor local average")
    mode.add_argument("--split-triple", action="store_true", help="also decompose the three-prime switched sums")
    args = parser.parse_args()
    if args.four_blocks or args.split_triple:
        check_four_blocks(args.split_triple)
    else:
        check(args.trimmed)
