"""Charge the actual b-mother bad ranks using the existing outward price tables."""

from fractions import Fraction
from pathlib import Path
import sys


CORE = Path(__file__).resolve().parents[2] / "right-core-1203"
sys.path.insert(0, str(CORE))

import CheckCompanionOrderFrontier as frontier


def main():
    original = frontier.layer
    prices = [CORE / name for name in (
        "SharpCompanionCaps.json", "ConditionalCaps.json", "BuchstabCaps.json",
    )]
    base = 14_289_565_032
    units = 10**12

    def fails_two_p9(rank, low, middle):
        return (rank >= 10 and (low < rank - 10 or low + middle < rank - 9)
                or rank == 12 and low < 3)

    def layer(mode, r, s, low_r, low_s, mid_r, mid_s):
        if mode == "two_p9_after_peeling":
            return (fails_two_p9(r, low_r, mid_r)
                    or fails_two_p9(s, low_s, mid_s))
        if mode == "odd_high_two_low":
            return (r == 11 and s == 9 and low_r <= 1
                    or s == 11 and r == 9 and low_s <= 1)
        if mode == "odd_both_one_low":
            return {r, s} == {9, 11} and min(low_r, low_s) == 0
        return original(mode, r, s, low_r, low_s, mid_r, mid_s)

    rows = (
        ("shortmix+midmin:4+lowmin:1+two_p9_after_peeling", 14_210_323_886),
        ("shortmix+midmin:4+lowmin:1+odd_high_two_low", 13_982_810_815),
        ("shortmix+midmin:4+lowmin:1+odd_both_one_low", 14_254_304_126),
    )
    try:
        frontier.layer = layer
        for mode, upper in rows:
            fee = frontier.run(mode, extra=True, paths=prices)
            assert (fee * units).__ceil__() == upper
            remainder = Fraction(base - upper, units)
            assert remainder > 0
    finally:
        frontier.layer = original


if __name__ == "__main__":
    main()

