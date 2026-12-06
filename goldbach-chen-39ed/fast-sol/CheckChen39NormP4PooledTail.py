"""Outward certificates for pooled companion ranks in the norm-P4 bank."""

from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from math import ceil, isqrt, prod
from pathlib import Path
import runpy
import sys


SOURCE = (Path(__file__).resolve().parent.parent / "astra-central" / "marked-loss-1203"
          / "bilinear" / "CheckNormP4CompanionTail.py")


def pooled_fee(grid, scale, polynomial, rank, tags, cutoff):
    cutoff = Q(cutoff)
    active_fraction = 1 - Q(2 * tags, rank) / cutoff
    assert active_fraction > 0
    integral = Q(0)
    for cell in range(ceil(grid * cutoff)):
        upper = min(Q(cell + tags, grid), cutoff)
        radius = (Q(".9997") - upper) / 2
        split = min(Q(".036"), radius / 2)
        price_square_denominator = split * (radius - split / 2) ** 3
        denominator = isqrt(int(price_square_denominator * scale**2))
        integer_sieve_price = Q(101 * scale, 100 * denominator)
        convolution_mass = Q(polynomial[tags][cell], scale)
        upper_weight = 1 - Q(cell, grid) / cutoff
        integral += integer_sieve_price * convolution_mass * upper_weight
    ordered_tags = prod(range(rank - tags + 1, rank + 1))
    return 2**tags * integral / (ordered_tags * active_fraction)


def main():
    original_argv = sys.argv
    try:
        sys.argv = [str(SOURCE), ".000006"]
        with redirect_stdout(StringIO()):
            original = runpy.run_path(str(SOURCE))
    finally:
        sys.argv = original_argv
    grid, scale, polynomial = (original[key] for key in ("N", "SCALE", "poly"))
    assert Q(".4998") + 33 * Q(".000006") == Q(".499998")
    assert Q(".9997") + 33 * Q(".000006") == Q(".999898")

    single = {
        rank: ceil(original["fee"](1, rank, tags, cutoff) * 10**9 / 2)
        for rank, tags, cutoff in ((29, 17, ".76"), (30, 18, ".77"),
                                   (31, 19, ".78"), (32, 20, ".78"))
    }
    pooled = {
        rank: ceil(pooled_fee(grid, scale, polynomial, rank, tags, cutoff) * 10**9)
        for rank, tags, cutoff in ((49, 19, ".90"), (50, 20, ".91"))
    }
    before_debits = Q(".003242747137392") - Q(".00001")
    costs = (
        ("both <=29, sum <=49", 2 * single[30] + pooled[50], Q(".00054")),
        ("both <=30, sum <=48", 2 * single[31] + pooled[49], Q(".00006")),
        ("V<=28, U<=31, sum <=49", single[29] + single[32] + pooled[50], Q(".00003")),
    )
    print("single and pooled tail upper costs (units 1e-9):", single, pooled)
    for name, rounded_cost, safe_margin in costs:
        remain = before_debits - Q(rounded_cost, 10**9)
        assert remain > safe_margin
        print(name, "fee*1e9", rounded_cost, "remaining above", str(safe_margin))


if __name__ == "__main__":
    main()
