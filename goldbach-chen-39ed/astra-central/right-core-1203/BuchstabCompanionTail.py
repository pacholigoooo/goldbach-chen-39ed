"""Outward companion-order caps from successive true least-factor marks.

After extracting the prescribed real prefix, consider the least remaining
prime. It either exceeds the next angular endpoint or lies in the current
bin. In the second case mark it once and drop the condition that the other
primes exceed this particular prime, retaining the bin's lower endpoint.
On the actual rows the marks are distinct. After CRT and the pure-product
progression estimate, enlarging to the whole ordered bin only increases
the nonnegative harmonic integral. Fixed-bin PNT gives its mass log(hi/lo).
The total marked exponent stays within the original half-level budget.
"""

import argparse
from array import array
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json

from ConditionalCompanionTail import (
    A, B, C, D, LEVEL_MARGIN, OUTPUT, STEP, UNITS, Y, known_prefix,
    inverse_upper, log_up,
)


FIXED = 10**12


def up_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


class TailDP:
    def __init__(self, grid):
        self.grid = grid
        self.first_bin = (B * grid).__floor__()
        self.last = ((D - LEVEL_MARGIN) * grid).__ceil__() - 1
        self.logs = [0] * self.last
        self.prices = [None] * self.last
        self.prices[self.first_bin:] = [
            array("Q", ((FIXED * inverse_upper(A, C, D - Q(s, grid), Q(b, grid)))
                        .__ceil__() for s in range(self.last + 1)))
            for b in range(self.first_bin, self.last)
        ]
        for b in range(self.first_bin, self.last):
            self.logs[b] = log_up(Q(b, grid), Q(b + 1, grid))

    def layer(self, count, width, previous):
        """For fixed count + width, keep only the preceding count layer."""
        size = self.last + 1
        current = [None] * (self.last + 1)
        for b in range(self.last - 1, self.first_bin - 1, -1):
            plain = self.prices[b]
            row = array("Q", [0]) * size
            advance = current[b + 1]
            marked = previous[b] if previous is not None else None
            last_possible = min(self.last, self.grid + width - count * b - 1)
            for upper in range(width, last_possible + 1):
                price = plain[upper]
                next_upper = upper + b + 1
                if marked is not None and advance is not None and next_upper < size:
                    price = min(price, advance[upper] + up_div(
                        self.logs[b] * marked[next_upper], UNITS))
                row[upper] = price
            current[b] = row
        return current

    def assign(self, jobs, totals):
        for invariant, by_count in sorted(jobs.items()):
            previous = None
            for count in range(max(by_count) + 1):
                current = self.layer(count, invariant - count, previous)
                for key, upper, b, mass in by_count.get(count, ()):
                    totals[key] += mass * current[b][upper]
                previous = current


def export_caps(path, orders, max_low=12, max_middle=12, cap=12, grid=250):
    """Write a table in the ConditionalCaps format, using exact outward units."""
    solver = TailDP(grid)
    payload = dict(
        units=OUTPUT, a=str(A), c=str(C), B=str(B), Y=str(Y), step=str(STEP),
        grid=grid, cap=cap, orders={},
    )
    jobs = defaultdict(lambda: defaultdict(list))
    totals = defaultdict(int)
    normalizers = {}
    for m in range(max_low + 1):
        for h in [None, *range(min(max_middle, cap - m) + 1)]:
            exact = h is not None
            mid = h if exact else 0
            if m * B + mid * Y + LEVEL_MARGIN >= D:
                continue
            known = m + mid
            start = m * C + mid * B
            b = ((Y if exact else B) * grid).__floor__()
            prefix = defaultdict(int)
            fallback = 0
            for i, mass in enumerate(known_prefix(m, mid)):
                if not mass:
                    continue
                left = start + i * STEP
                right = left + known * STEP
                lower = (left * grid).__floor__()
                upper = (right * grid).__ceil__()
                if upper > solver.last:
                    price = (FIXED * inverse_upper(A, C, D - right, Q(b, grid)))
                    fallback += mass * price.__ceil__()
                else:
                    prefix[lower, upper] += mass
            normalizers[m, h] = FIXED * UNITS**known * factorial(m) * factorial(mid)
            for order in orders:
                key = order, m, h
                totals[key] += fallback
                count = max(0, order - known)
                for (lower, upper), mass in prefix.items():
                    if lower + count * b >= grid:
                        continue
                    invariant = upper - lower + count
                    jobs[invariant][count].append((key, upper, b, mass))

    solver.assign(jobs, totals)

    def get(order, m, h):
        if (m, h) not in normalizers:
            return None
        return up_div(OUTPUT * totals[order, m, h], normalizers[m, h])

    for order in orders:
        payload["orders"][str(order)] = dict(
            unrestricted=[get(order, m, None) for m in range(max_low + 1)],
            exact=[[get(order, m, h) for h in range(min(max_middle, cap - m) + 1)]
                   for m in range(max_low + 1)],
        )
    path.write_text(json.dumps(payload, separators=(",", ":")) + "\n",
                    encoding="utf-8")
    return payload


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--orders", type=int, nargs="+", default=[10, 11, 12])
    parser.add_argument("--grid", type=int, choices=[200, 250], default=250)
    parser.add_argument("--cap", type=int, default=12)
    parser.add_argument("--max-low", type=int, default=12)
    parser.add_argument("--max-middle", type=int, default=12)
    args = parser.parse_args()
    if not 0 <= args.max_low <= args.cap or args.max_middle < 0:
        parser.error("require 0 <= max-low <= cap and max-middle >= 0")
    result = export_caps(args.output, args.orders, args.max_low, args.max_middle,
                         args.cap, args.grid)
    for order, row in result["orders"].items():
        print(order, "unrestricted / 10^18:", *row["unrestricted"])
