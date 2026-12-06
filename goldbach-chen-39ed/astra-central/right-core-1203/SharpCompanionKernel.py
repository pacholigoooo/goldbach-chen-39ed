"""Outward full-Dickman kernel and companion caps for the fixed two-bin row.

The original Dickman lower table bounds the density on each mesh cell.
The linear and quadratic positive parts integrate that step function
exactly. In the two-variable integral, grouping a few cells only in the
second variable and charging their right endpoint gives a lower bound.
All numerator arithmetic is integer; the former kernel is a fallback.
"""

import argparse
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from pathlib import Path
import json

from ConditionalCompanionTail import (
    A, B, C, D, LEVEL_MARGIN, MOMENTS, OUTPUT, STEP, UNITS, Y,
    inverse_upper, known_prefix, marker_moment, pack, subset_floor, unpack,
)
from JointHighCompanions import OUTPUT_SCALE, RHO_MESH, TIGHT_EULER_HI, dickman_lower


LATTICE = 4_000_000
BLOCK = 4


@cache
def dickman_data():
    cells = dickman_lower()[0][1:]
    zero, first, second = [0], [0], [0]
    for j, value in enumerate(cells):
        value = int(value)
        zero.append(zero[-1] + value)
        first.append(first[-1] + (2 * j + 1) * value)
        second.append(second[-1] + (3 * j * j + 3 * j + 1) * value)
    blocks = []
    for start in range(0, len(cells), BLOCK):
        stop = min(start + BLOCK, len(cells))
        blocks.append((stop, zero[stop] - zero[start]))
    return cells, zero, first, second, blocks


def linear_numerator(limit, width, cells, zero, first):
    n, remainder = divmod(limit, width)
    if n >= len(cells):
        n = len(cells)
        partial = 0
    else:
        partial = int(cells[n]) * remainder**2
    return width * (2 * limit * zero[n] - width * first[n]) + partial


def square_numerator(limit, width, cells, zero, first, second):
    n, remainder = divmod(limit, width)
    if n >= len(cells):
        n = len(cells)
        partial = 0
    else:
        partial = int(cells[n]) * remainder**3
    return width * (3 * limit**2 * zero[n] - 3 * limit * width * first[n]
                    + width**2 * second[n]) + partial


@cache
def sharp_inverse_upper(a, c, level, rough):
    former = inverse_upper(a, c, level, rough)
    widths = [value * LATTICE / RHO_MESH for value in (a, rough)]
    limit = (level * LATTICE / 2).__floor__()
    if not limit or any(v.denominator != 1 for v in widths):
        return former
    wa, wb = map(int, widths)
    cells, zero, first, second, blocks = dickman_data()
    weak_num = 0
    for endpoint, mass in blocks:
        remaining = limit - endpoint * wb
        if remaining <= 0:
            break
        weak_num += mass * linear_numerator(remaining, wa, cells, zero, first)
    strong_num = square_numerator(limit, wb, cells, zero, first, second)
    if not weak_num or not strong_num:
        return former
    mass_scale = OUTPUT_SCALE * RHO_MESH
    weak_raw = Q(weak_num, 2 * wa * LATTICE * mass_scale**2)
    strong_raw = Q(strong_num, 3 * wb * LATTICE**2 * mass_scale)
    e = TIGHT_EULER_HI
    weak = e**3 * c / weak_raw
    strong = 2 * e**3 * a * c / strong_raw
    return min(former, c * (weak + strong) / (2 * rough))


@cache
def price(rough, marked_sum):
    return (UNITS * sharp_inverse_upper(A, C, D - marked_sum, rough)).__ceil__()


@cache
def prefix_mass(m, h):
    known = m + h
    first = m * C + h * B
    normalizer = UNITS**known * factorial(m) * factorial(h)
    cells = tuple((first + j * STEP, first + (j + known) * STEP, w)
                  for j, w in enumerate(known_prefix(m, h)) if w)
    return cells, normalizer


@cache
def plain_prefix(m, h, rough):
    cells, normalizer = prefix_mass(m, h)
    numerator = sum(w * price(rough, upper) for _, upper, w in cells)
    return Q(numerator, UNITS * normalizer)


def middle_tail(cap):
    other, exact = [], []
    for m in range(cap + 1):
        available = cap - m
        plain = []
        direct = []
        for k in range(available + 1):
            if m * B + k * Y + LEVEL_MARGIN >= D:
                break
            plain.append(plain_prefix(m, k, B))
            direct.append(plain_prefix(m, k, Y))
        tail = [min(value / comb(h, k) for k, value in enumerate(plain) if k <= h)
                for h in range(available + 1)] + [Q(0)]
        for h in reversed(range(len(direct))):
            tail[h] = min(tail[h], direct[h] + tail[h + 1])
        for h in range(1, len(tail)):
            tail[h] = min(tail[h], tail[h - 1])
        other.append([(OUTPUT * x).__ceil__() for x in tail])
        exact.append([(OUTPUT * x).__ceil__() for x in direct]
                     + [None] * (available + 1 - len(direct)))
    return other, exact


@cache
def priced_moment(rough, cutoff, degree):
    moment = marker_moment(rough, cutoff, degree)
    last_prefix = ((D - LEVEL_MARGIN - degree * cutoff) / STEP).__ceil__() - 1
    offset = degree * (int(rough / STEP) + 1)
    prices = [price(rough, (offset + j) * STEP)
              for j in range(last_prefix + len(moment))]
    width = ((sum(moment) * max(prices)).bit_length() + 7) // 8
    packed = pack(reversed(moment), width) * pack(prices, width)
    coefficients = unpack(packed, width, len(moment) + len(prices) - 1)
    return tuple(coefficients[len(moment) - 1:])


def richert_cap(order, m, h=None):
    rough = B if h is None else Y
    h = 0 if h is None else h
    cells, normalizer = prefix_mass(m, h)
    total = Q(0)
    for lower, upper, mass in cells:
        best = Q(price(rough, upper), UNITS)
        for cutoff, degree in MOMENTS:
            if upper + degree * cutoff + LEVEL_MARGIN >= D:
                continue
            minimum = subset_floor(order - m - h, lower, rough, cutoff, degree)
            if not minimum:
                continue
            weighted = priced_moment(rough, cutoff, degree)[int(upper / STEP)]
            fee = Q(weighted, UNITS**(degree + 1) * factorial(degree)) / minimum
            best = min(best, fee)
        total += mass * best
    return (OUTPUT * total / normalizer).__ceil__()


def export_caps(path, orders, cap=12):
    other, exact = middle_tail(cap)
    payload = dict(
        units=OUTPUT, a=str(A), c=str(C), B=str(B), Y=str(Y), step=str(STEP),
        cap=cap, dickman_block=BLOCK, other_upper=other, other_exact=exact, orders={},
    )
    for order in orders:
        payload["orders"][str(order)] = dict(
            unrestricted=[richert_cap(order, m) for m in range(5)],
            exact=[[richert_cap(order, m, h) if entry is not None else None
                    for h, entry in enumerate(row)] for m, row in enumerate(exact)],
        )
    path.write_text(json.dumps(payload, separators=(",", ":")) + "\n",
                    encoding="utf-8")
    return payload


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--orders", type=int, nargs="*", default=[7, 8, 9, 10, 11, 12])
    args = parser.parse_args()
    result = export_caps(args.output, args.orders)
    print("Sharp ordinary and conditional caps:", args.output)
    for order, row in result["orders"].items():
        print(order, "unrestricted / 10^18:", *row["unrestricted"])
