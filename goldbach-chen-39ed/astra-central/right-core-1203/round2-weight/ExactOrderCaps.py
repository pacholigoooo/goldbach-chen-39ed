"""Buchstab caps when the opposite companion has one prescribed exact order."""

import argparse
from array import array
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import BuchstabCompanionTail as buchstab
from SharpCompanionKernel import sharp_inverse_upper
from ConditionalCompanionTail import A, B, C, D, LEVEL_MARGIN


class ExactOrderDP(buchstab.TailDP):
    def __init__(self, grid):
        self.grid = grid
        self.first_bin = (B * grid).__floor__()
        self.last = ((D - LEVEL_MARGIN) * grid).__ceil__() - 1
        self.logs = [0] * self.last
        self.prices = [None] * self.last
        self.last_factor = array("Q", [0]) * (self.last + 1)
        for s in range(self.last + 1):
            # The last factor has exponent 1-S+O(1/log X). One full
            # grid interval keeps the fixed lower cutoff strictly valid.
            strict = Q(grid - s - 1, grid)
            self.last_factor[s] = self.price(s, strict)
        for b in range(self.first_bin, self.last):
            rough = Q(b, grid)
            self.logs[b] = buchstab.log_up(rough, Q(b + 1, grid))
            self.prices[b] = array("Q", (self.price(s, rough)
                                         for s in range(self.last + 1)))

    def price(self, marked, rough):
        return (buchstab.FIXED * sharp_inverse_upper(
            A, C, D - Q(marked, self.grid), rough)).__ceil__()

    def layer(self, count, width, previous):
        if count >= 2:
            return super().layer(count, width, previous)
        size = self.last + 1
        out = [None] * size
        for b in range(self.first_bin, self.last):
            row = array("Q", [0]) * size
            if count:
                stop = min(self.last, self.grid + width - b - 1)
                for s in range(width, stop + 1):
                    row[s] = min(self.prices[b][s], self.last_factor[s])
            # At count zero the whole companion would be included among
            # the marks, whose exponent is strictly below one half.
            out[b] = row
        return out


def export(path, orders):
    former = buchstab.TailDP
    try:
        buchstab.TailDP = ExactOrderDP
        result = buchstab.export_caps(path, orders)
    finally:
        buchstab.TailDP = former
    for order in orders:
        row = result["orders"][str(order)]
        for m in range(len(row["unrestricted"])):
            if m >= order:
                row["unrestricted"][m] = 0
            for h, value in enumerate(row["exact"][m]):
                if value is not None and m + h >= order:
                    row["exact"][m][h] = 0
    result["exact_order_only"] = True
    path.write_text(json.dumps(result, separators=(",", ":")) + "\n",
                    encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--orders", type=int, nargs="+", default=[9, 12])
    args = parser.parse_args()
    export(args.output, args.orders)
