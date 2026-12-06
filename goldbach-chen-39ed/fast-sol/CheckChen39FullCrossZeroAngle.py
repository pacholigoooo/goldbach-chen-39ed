"""Rational box upper bound for one smooth axis with saturated character debits."""

from fractions import Fraction as Q
from math import ceil, factorial


GRID = 800
WEIGHT_SCALE = 10**7
INERT_CUT = Q(1, 1000)
SPLIT_CUT = Q(33, 10000)
LARGEST_CUT = Q(2467, 10000)
COMPLEMENT_CUT = Q(489, 1000)
MAX_FACTORS = 16
# A normalized physical endpoint differs from 1 by o(1).
ENDPOINT_SLACK = 1


def weights(cut):
    cells = []
    for i in range(int(GRID * LARGEST_CUT) + 1):
        lo = max(Q(i, GRID), cut)
        hi = min(Q(i + 1, GRID), LARGEST_CUT)
        if lo >= hi:
            cells.append(0)
            continue
        # Trapezoid upper bound for the convex density 1/(2*x).
        cells.append(ceil(WEIGHT_SCALE * (hi - lo) * (1 / lo + 1 / hi) / 4))
    return cells


class Convolution:
    """Packed nonnegative coefficient arrays with no carries."""

    def __init__(self, inert, split):
        coefficient_bound = (1 + sum(inert) + sum(split)) ** MAX_FACTORS
        self.width = (coefficient_bound.bit_length() + 7) // 8
        self.bits = 8 * self.width
        self.limit = GRID + 1
        self.clip = self.mask(self.limit + 1)

    def mask(self, count):
        return (1 << (self.bits * count)) - 1 if count > 0 else 0

    def pack(self, coefficients):
        return int.from_bytes(b"".join(
            x.to_bytes(self.width, "little") for x in coefficients
        ), "little")

    def mul(self, left, right):
        return (left * right) & self.clip

    def powers(self, p, degree):
        out = [1]
        for _ in range(degree):
            out.append(self.mul(out[-1], p))
        return out

    def high(self, p, first):
        return p - (p & self.mask(first))

    def low(self, p, last):
        return p & self.mask(last + 1)

    def sum(self, p, first, last):
        first = max(0, first)
        last = min(last, self.limit)
        if not p or first > last:
            return 0
        piece = (p >> (first * self.bits)) & self.mask(last - first + 1)
        word_count = (piece.bit_length() + self.bits - 1) // self.bits
        raw = piece.to_bytes(word_count * self.width, "little")
        return sum(int.from_bytes(raw[i:i+self.width], "little")
                   for i in range(0, len(raw), self.width))


def angular_upper():
    inert, split = weights(INERT_CUT), weights(SPLIT_CUT)
    conv = Convolution(inert, split)
    inert_all = conv.pack(inert)
    split_powers = conv.powers(conv.pack(split), MAX_FACTORS - 5)
    previous = [0] * (MAX_FACTORS - 2)
    tally = {(j, h): [0, 0, 0] for j in range(5, MAX_FACTORS, 2)
             for h in range(MAX_FACTORS + 1 - j)}
    for b, weight in enumerate(inert):
        if not weight:
            continue
        below = conv.powers(conv.low(inert_all, b), MAX_FACTORS - 3)
        above = conv.high(inert_all, b)
        top_and_split = [conv.mul(above, p) for p in split_powers]
        for j in range(5, MAX_FACTORS, 2):
            bulk_count = j - 2
            bulk_low = ceil((1-COMPLEMENT_CUT)*GRID) - bulk_count - ENDPOINT_SLACK
            bulk = conv.high(below[bulk_count], bulk_low)
            # Only outward-weight products whose largest bulk bin is b.
            max_bulk = conv.high(below[bulk_count]-previous[bulk_count], bulk_low)
            for h in range(MAX_FACTORS + 1 - j):
                integrated = j + h - 1
                lo = ceil((1-LARGEST_CUT)*GRID) - integrated - ENDPOINT_SLACK
                if max_bulk:
                    # Omit one of the two largest inert factors. The other
                    # distinguished factor and all split factors are explicit.
                    tally[j, h][0] += conv.sum(
                        conv.mul(max_bulk, top_and_split[h]),
                        lo, GRID-b+ENDPOINT_SLACK,
                    )
                # Omit a bulk inert factor. Both largest inert factors are
                # explicit, with their smaller factor in bin b.
                bounded = conv.low(top_and_split[h], int(COMPLEMENT_CUT*GRID)-b)
                if bounded:
                    tally[j, h][1] += weight * conv.sum(
                        conv.mul(below[bulk_count-1], bounded),
                        GRID-(b+1)-integrated-b-ENDPOINT_SLACK,
                        int((1-INERT_CUT)*GRID)-b+ENDPOINT_SLACK,
                    )
                if h and bulk:
                    # Omit a split factor. Both largest inert factors and
                    # the entire inert bulk are explicit.
                    tally[j, h][2] += weight * conv.sum(
                        conv.mul(bulk, top_and_split[h-1]),
                        lo-b, int((1-SPLIT_CUT)*GRID)-b+ENDPOINT_SLACK,
                    )
        previous = below

    totals = [Q(0), Q(0), Q(0)]
    for (j, h), amounts in tally.items():
        bulk_count = j-2
        scale = WEIGHT_SCALE ** (j+h-1)
        totals[0] += Q(amounts[0], scale*factorial(bulk_count)*factorial(h))
        totals[1] += Q(amounts[1], scale*factorial(bulk_count-1)*factorial(h))
        if h:
            totals[2] += Q(amounts[2], scale*factorial(bulk_count)*factorial(h-1))
    return totals


def check_budget(totals):
    angle = sum(totals)
    assert angle < Q(27, 1000)
    gamma_exp = Q(891, 500)
    chen_cut = Q(92, 1000)
    tag_top = SPLIT_CUT
    remaining_length = 1-2*tag_top
    reverse_level = Q(24999, 50000)*remaining_length-2*tag_top
    weak = 2*gamma_exp*INERT_CUT/(reverse_level-2*(chen_cut+INERT_CUT))
    strong = (2*gamma_exp**2*chen_cut*INERT_CUT
              / (reverse_level/2-INERT_CUT)**2)
    rate = SPLIT_CUT/INERT_CUT*(weak+strong)/(2*remaining_length)
    assert rate < Q(36, 1000)
    reserve = Q(10124355165-7498478804, 10**12)
    assert reserve - 2*Q(36, 1000)*Q(27, 1000) > Q(68, 100000)
    t = Q(23, 43)
    log_lower = 2*sum(t**(2*j+1)/(2*j+1) for j in range(10))
    label = (log_lower/2)**4/4
    assert label > Q(317, 10000)
    assert (reserve-2*Q(36, 1000)*Q(27, 1000))*label > Q(21, 10**6)
    print("grid", GRID, "cells", len(weights(INERT_CUT)), "endpoint slack", ENDPOINT_SLACK)
    print("omitted-top / omitted-bulk / omitted-split upper parts (1e-9)",
          [ceil(x*10**9) for x in totals])
    print("total upper (1e-9)", ceil(angle*10**9))
    print("rate upper (1e-9)", ceil(rate*10**9))
    print("certified remaining four-tag coefficient >", Q(21, 10**6))


if __name__ == "__main__":
    check_budget(angular_upper())
