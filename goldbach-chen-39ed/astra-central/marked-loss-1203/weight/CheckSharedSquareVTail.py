"""Integer bounds for the V-mother Selberg denominator and V-rank tail."""

from argparse import ArgumentParser
from fractions import Fraction
from math import factorial


SCALE = 10**18
EXP_GAMMA_UPPER = Fraction(1782, 1000)


def ceil_div(numerator, denominator):
    return -(-numerator // denominator)


def grid_index(value, grid):
    index = value * grid
    if index.denominator != 1:
        raise ValueError(f"{value} is not on the grid 1/{grid}")
    return index.numerator


def multiply(left, right, upper):
    """Pack positive integer coefficients without carries, then round outwards."""
    size = len(left)
    bound = size * max(left) * max(right)
    width = max(1, (bound.bit_length() + 7) // 8)

    def pack(values):
        return int.from_bytes(b"".join(v.to_bytes(width, "little") for v in values), "little")

    digit_bits = 8 * width * size
    product = (pack(left) * pack(right)) & ((1 << digit_bits) - 1)
    data = product.to_bytes(width * size, "little")
    round_outward = ceil_div if upper else int.__floordiv__
    return [
        round_outward(int.from_bytes(data[i:i + width], "little"), SCALE)
        for i in range(0, len(data), width)
    ]


def split_moments(grid, radius, cutoff, upper):
    """Moment k is the integral of (R-sum(u))_+^2 times product du/u."""
    endpoint = radius * grid
    size = ceil_div(endpoint.numerator, endpoint.denominator) + 1
    first = grid_index(cutoff, grid)
    bins = [0] * first + [
        ceil_div(SCALE, i) if upper else SCALE // (i + 1)
        for i in range(first, size)
    ]
    polynomial = [SCALE] + [0] * (size - 1)
    denominator = (grid * endpoint.denominator) ** 2
    result = []
    for order in range(1, 6):
        polynomial = multiply(polynomial, bins, upper)
        shift = 0 if upper else order
        numerator = sum(
            coefficient * max(0, endpoint.numerator - (index + shift) * endpoint.denominator) ** 2
            for index, coefficient in enumerate(polynomial)
        )
        result.append(ceil_div(numerator, denominator) if upper else numerator // denominator)
    return result


def shared_denominator(grid, radius, cutoff):
    """Lower bound using deletion Bonferroni through the fifth term."""
    low = split_moments(grid, radius, cutoff, False)
    high = split_moments(grid, radius, cutoff, True)
    bound = radius ** 2 / 2
    for order, (lo, hi) in enumerate(zip(low, high), 1):
        signed = -hi if order % 2 else lo
        bound += Fraction(signed, SCALE * 2 ** (order + 1) * factorial(order))
    return bound, low, high


def rank_tail(grid, cutoff, first_rank, last_rank=30):
    """Upper bound for the sum of uncolored sorted prime-product angles."""
    if not (2 <= first_rank <= last_rank <= grid and last_rank >= 6):
        raise ValueError("require 2 <= first_rank <= last_rank <= grid and last_rank >= 6")
    # log(1/cutoff) < 6 for the supported cutoffs. Insert sum(x_i)=1 in J_k.
    if not Fraction(1, 250) <= cutoff < 1:
        raise ValueError("tail requires 1/250 <= cutoff < 1")
    start = grid_index(cutoff, grid)
    bins = [0] * start + [ceil_div(SCALE, i) for i in range(start, grid + 1)]
    polynomial = bins
    eulerian = [1]
    result = 0
    for rank in range(2, last_rank + 1):
        polynomial = multiply(polynomial, bins, True)
        if rank >= first_rank:
            # The k-fold unit-box density at an integer s equals E(k-1,s-1)/(k-1)!.
            weighted = sum(weight * polynomial[grid - 1 - i] for i, weight in enumerate(eulerian))
            result += ceil_div(grid * weighted, factorial(rank) * factorial(rank - 1))
        eulerian = [
            (i + 1) * (eulerian[i] if i < len(eulerian) else 0)
            + (rank - i) * (eulerian[i - 1] if i else 0)
            for i in range(rank)
        ]
    remainder = Fraction(6**last_rank, factorial(last_rank)) / (1 - Fraction(6, last_rank + 1))
    return Fraction(result, SCALE) + remainder


def verify_constants():
    # H_n - log(n) - gamma >= sum_{k>=n} 1/(2(k+1)^2) >= 1/(2(n+1)).
    n = 100
    exponent = sum(Fraction(1, k) for k in range(1, n + 1)) - Fraction(1, 2 * (n + 1))
    base = sum(exponent**k / factorial(k) for k in range(51))
    remainder = exponent**51 / factorial(51) / (1 - exponent / 52)
    assert (base + remainder) / n < EXP_GAMMA_UPPER
    assert sum(Fraction(6**k, factorial(k)) for k in range(9)) > 250


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--a", type=Fraction, default=Fraction(".018"))
    parser.add_argument("--v", type=Fraction, default=Fraction(".0065"))
    parser.add_argument("--radius", type=Fraction, default=Fraction(".2499"))
    parser.add_argument("--grid", type=int, default=4000)
    parser.add_argument("--first-rank", type=int, default=11)
    args = parser.parse_args()
    verify_constants()
    if not 0 < args.a < args.radius < 1:
        raise ValueError("require 0 < a < radius < 1")
    denominator, low, high = shared_denominator(args.grid, args.radius, args.a)
    if denominator <= 0:
        raise ValueError("this Bonferroni denominator is not positive")
    angles = rank_tail(args.grid, args.v, args.first_rank)
    charge = EXP_GAMMA_UPPER * args.v * angles / denominator
    print(f"scale={SCALE} moments_lower={low} moments_upper={high}")
    print(f"denominator_lower_scaled={(denominator * SCALE).__floor__()}")
    print(f"rank_tail_upper_scaled={(angles * SCALE).__ceil__()}")
    print(f"charge_upper_scaled={(charge * SCALE).__ceil__()}")


if __name__ == "__main__":
    main()
