"""Outward rational bounds for extra factor shapes on three almost-prime rows."""

from fractions import Fraction as Q
from functools import cache

from CheckChen39FractionalMarksSol import (
    EULER_HI,
    LEVEL,
    SCALE,
    ceil_div,
    check_euler,
    convolve,
)


MESH = 10000
LARGEST_CELL = 20
PRIMARY = Q(".092")
COARSE = Q(".0045")


@cache
def capped_angles(cap):
    """Upper masses indexed by the actual number of prime factors."""
    assert (COARSE * MESH).denominator == (cap * MESH).denominator == 1
    first, last = int(COARSE * MESH), int(cap * MESH)
    one_label = [ceil_div(SCALE, j) for j in range(first, last)]
    offset = 0
    current = [SCALE]
    bounds = [Q(0), Q(0)]
    for free_slots in range(1, 12):
        offset += first
        high = MESH + 1 - first - offset
        current = [ceil_div(v, SCALE * free_slots)
                   for v in convolve(current, one_label, high)]
        # The final prime must be in the same band. The total exponent may
        # differ from one by less than a mesh unit on the physical window.
        low = max(0, MESH - 1 - last - free_slots - offset)
        bounds.append(Q(sum(current[low:high + 1]), SCALE))
    return bounds


@cache
def two_largest_angles(largest_floor, pair_cap):
    """Upper masses after the largest-prime failures have been removed."""
    first, start, pair = map(lambda x: int(x * MESH), (COARSE, largest_floor, pair_cap))
    bounds = [Q(0) for _ in range(13)]
    for left in range(start, pair - first + 1, LARGEST_CELL):
        right = min(left + LARGEST_CELL, pair - first + 1)
        other_cap = min(right, pair - left)
        if other_cap <= first:
            continue
        factors = [ceil_div(SCALE, j) for j in range(first, other_cap)]
        current = [SCALE]
        offset = 0
        for free_slots in range(1, 12):
            offset += first
            high = MESH + 1 - left - offset
            current = [ceil_div(v, SCALE * free_slots)
                       for v in convolve(current, factors, high)]
            low = max(0, MESH - 1 - right - free_slots - offset)
            bounds[free_slots + 1] += Q(MESH * sum(current[low:high + 1]), left * SCALE)
    return bounds


def price():
    radius = LEVEL / 2
    weak = EULER_HI * COARSE / (radius - PRIMARY - COARSE)
    strong = 2 * EULER_HI**2 * PRIMARY * COARSE / (radius - COARSE)**2
    assert weak + strong < Q(".096")
    return weak + strong


def verify(default_cap, rank12_cap, old_margin, min_new_margin, pair_cap=None):
    default_floor = max(default_cap, pair_cap / 2) if pair_cap else default_cap
    rank12_floor = max(rank12_cap, pair_cap / 2) if pair_cap else rank12_cap
    angles = sum(capped_angles(default_floor)[:12]) + capped_angles(rank12_floor)[12]
    if pair_cap:
        angles += sum(two_largest_angles(default_floor, pair_cap)[:12])
        angles += two_largest_angles(rank12_floor, pair_cap)[12]
    both_debit = angles * price()
    assert old_margin - both_debit > min_new_margin
    print(default_cap, rank12_cap, pair_cap,
          "fee upper", (both_debit * SCALE).__ceil__(),
          "net lower", ((old_margin - both_debit) * SCALE).__floor__(),
          "/", SCALE, flush=True)


if __name__ == "__main__":
    check_euler()
    verify(Q(".17"), Q(".17"), Q(".000297630958"), Q(".00004"))
    verify(Q(".165"), Q(".183"), Q(".000297630958"), Q(".00002"))
    verify(Q(".190"), Q(".235"), Q(".003541695540"), Q(".00019"))
    verify(Q(".199"), Q(".199"), Q(".003541695540"), Q(".00011"))
    verify(Q(".17"), Q(".17"), Q(".000297630958"), Q(".00001"), Q(".317"))
    verify(Q(".190"), Q(".235"), Q(".003541695540"), Q(".00005"), Q(".347"))
