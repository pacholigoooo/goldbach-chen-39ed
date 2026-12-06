"""Compare short prime minorants on the actual A/B rows at X=10^8."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from math import isqrt
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from CheckChen39HalfDivisorKernel import factors, marked_rights, wheel


X = 10**8
MAX_CENTERS = ((7 * X // 8 + 2) // 5, 7 * X // 8)


def floor_root(number, order):
    low = 0
    high = 1 << ((number.bit_length() + order - 1) // order)
    while high - low > 1:
        mid = (high + low) // 2
        if mid**order <= number:
            low = mid
        else:
            high = mid
    return low


def degree_two_bound(count, j):
    return Fraction(2*j*count - count*(count-1), j*(j+1))


def eligible_marks(u, w):
    return tuple(sorted(((prime, color) for color, center in enumerate((u, w))
                         for prime in factors(center) if prime**3 <= center), reverse=True))


def even_prefix(product, tail, level):
    if product * tail[0][0] > level:
        return 0
    return 1 + sum(odd_prefix(product * prime, tail[i+1:], level)
                   for i, (prime, _) in enumerate(tail[1:], start=1))


def odd_prefix(product, children, level):
    return -1 + sum(even_prefix(product * prime, children[i:], level)
                    for i, (prime, _) in enumerate(children))


def mark_count_cap(root, root_color, low, color_mask):
    capacity = 0
    for color, upper in enumerate(MAX_CENTERS):
        if not (color_mask & (1 << color)):
            continue
        product = root if color == root_color else 1
        while product * low <= upper:
            product *= low
            capacity += 1
    return capacity


@cache
def options(root, root_color, level):
    bands = {11, isqrt(level//root)+1}
    for exponent in (120, 140, 160, 170, 180, 190, 200, 210, 220, 230, 240, 250, 270):
        bands.add(floor_root(X**exponent, 1000)+1)
    linear_end = min(root-1, level//root)
    quad_end = min(root-1, isqrt(level//root))
    output = []
    for lower in sorted(bands):
        for colors in (1, 2, 3):
            if lower <= linear_end:
                cap = mark_count_cap(root, root_color, lower, colors)
                if cap:
                    output.append((lower, linear_end, colors, cap, 0))
            if lower <= quad_end:
                for j in (1, 2, 3):
                    output.append((lower, quad_end, colors, 0, j))
    return tuple(output)


def raw_count(children, rule):
    low, high, colors, _, _ = rule
    return sum(low <= q <= high and colors & (1 << hue) != 0 for q, hue in children)


def score(count, rule):
    *_, cap, j = rule
    if cap:
        assert count <= cap
        return Fraction(count, cap)
    return degree_two_bound(count, j)


def candidates(n, right_rows):
    for q, u, w, right_labels in right_rows[wheel(n)]:
        assert u <= MAX_CENTERS[0] and w <= MAX_CENTERS[1]
        p = n-q
        fp, fy = factors(p), factors(p+2)
        if len(fp) != 1 or len(fy) > 2 or len(set(fp+fy)) != len(fp)+len(fy):
            continue
        if right_labels.intersection(fp+fy):
            continue
        yield q, u, w


def audit(cut):
    level = floor_root(X**cut, 1000)
    right_rows = {(b, r): marked_rights(X, b, r)
                  for b, r in (("A", 347), ("A", 647), ("B", 353), ("B", 653))}
    totals = Counter()
    first_new_positive = None
    first_blocker = None
    for n in range(150_000_004, 150_006_004, 6):
        samples = []
        sums = {}
        for q, u, w in candidates(n, right_rows):
            marks = eligible_marks(u, w)
            real = len(factors(u)) == len(factors(w)) == 1
            assert real == (not marks)
            assert all(prime <= level for prime, _ in marks)
            standard = 1
            star_values = []
            for i, key in enumerate(marks):
                root, color = key
                children = marks[i+1:]
                orig = odd_prefix(root, children, level)+1
                standard += orig-1
                choices = options(root, color, level)
                base, data = sums.setdefault(key, [0, [[0, 0] for _ in choices]])
                sums[key][0] = base + orig
                for j, rule in enumerate(choices):
                    count = raw_count(children, rule)
                    data[j][0] += count
                    data[j][1] += count*(count-1)
                star_values.append(orig)
            assert standard <= real
            if len(marks) == 3 and first_blocker is None:
                i, j, k = (key[0] for key in marks)
                if i*j <= level < i*j*k and i*k*k <= level:
                    assert i*j*j > level and standard == 0
                    first_blocker = (n, q, marks)
            samples.append((q, marks, tuple(star_values), standard, real))

        picked = {}
        for key, (original, data) in sums.items():
            best = max(original, 0)
            if original < 0:
                picked[key] = None
            for rule, (sum_count, sum_pairs_twice) in zip(options(*key, level), data):
                *_, capacity, j = rule
                recovery = (Fraction(sum_count, capacity) if capacity else
                            Fraction(2*j*sum_count-sum_pairs_twice, j*(j+1)))
                if recovery > best:
                    picked[key] = rule
                    best = recovery

        orig_total = sum(sample[3] for sample in samples)
        new_total = 0
        real_total = sum(sample[4] for sample in samples)
        for _, marks, old_stars, original, real in samples:
            newer = original
            for i, (key, before) in enumerate(zip(marks, old_stars)):
                if key in picked:
                    rule = picked[key]
                    recovery = score(raw_count(marks[i+1:], rule), rule) if rule is not None else 0
                    newer += recovery-before
            assert newer <= real
            new_total += newer
        assert orig_total <= new_total <= real_total
        if orig_total <= 0 < new_total and first_new_positive is None:
            first_new_positive = (n, orig_total, str(new_total), real_total)
        totals.update({"points": len(samples), "true_witnesses": real_total,
                       "targets_improved": new_total > orig_total,
                       "old_positive": orig_total > 0, "new_positive": new_total > 0,
                       "old_net": orig_total, "new_net": new_total,
                       "old_positive_parts": max(0, orig_total), "new_positive_parts": max(0, new_total)})
    print("cut", cut, "integer level", level)
    print({key: str(value) for key, value in totals.items()})
    print("First new positive same-target score:", first_new_positive)
    print("First real three-mark blocker:", first_blocker)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("cuts", nargs="*", type=int, default=[490])
    for requested_cut in parser.parse_args().cuts:
        audit(requested_cut)
