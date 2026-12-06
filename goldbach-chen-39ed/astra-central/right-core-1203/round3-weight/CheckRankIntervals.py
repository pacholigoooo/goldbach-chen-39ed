"""Pay an interval of exact ordered companion ranks on the independent-cap row."""

import argparse
from fractions import Fraction
from pathlib import Path
import sys


CORE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CORE))
import CheckCompanionOrderFrontier as frontier


BASE_SCORE = Fraction(14289565032, 10**12)


def rank_interval(first, lower, upper, reverse=False):
    """Keep both P12 caps and charge just the specified ordered rank interval."""
    original = frontier.layer

    def layer(mode, left, right, low_left, low_right, mid_left, mid_right):
        if reverse:
            left, right = right, left
        return left % 100 == first and lower <= right % 100 <= upper

    try:
        frontier.layer = layer
        fee = frontier.run(
            "ordered_rank_interval",
            extra=min(first, lower) < 10,
            paths=[CORE / filename for filename in (
                "SharpCompanionCaps.json", "ConditionalCaps.json", "BuchstabCaps.json",
            )],
        )
    finally:
        frontier.layer = original
    return BASE_SCORE - fee


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("lower", type=int)
    parser.add_argument("upper", type=int)
    parser.add_argument("--reverse", action="store_true")
    parser.add_argument("--min-margin", type=Fraction)
    args = parser.parse_args()
    if not (6 <= args.first <= 12 and 6 <= args.lower <= args.upper <= 12):
        parser.error("ranks must lie between 6 and 12")
    margin = rank_interval(args.first, args.lower, args.upper, args.reverse)
    if args.min_margin is not None:
        assert margin > args.min_margin
