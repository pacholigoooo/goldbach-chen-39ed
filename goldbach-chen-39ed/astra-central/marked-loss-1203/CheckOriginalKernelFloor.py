"""Outward constants for the zero-kernel part of the original two-P12 stock."""
import argparse
from fractions import Fraction as Q
from math import gcd, prod
from pathlib import Path
import sys

import CheckSignedCubeFace as source


HERE = Path(__file__).resolve().parent
K = Q(".0035")
MARK = Q(".302")
GRID = 10000
BASE_UNIT = 10**12
OUT = source.UNIT
BASE_LOWER = 32_240_670_258
TAIL_UPPER = 17_642_295_041
PREFIX_LOWER = 2_900_692_759


def upper_for_support(g, strong):
    """Charge all G>0, including primes and both sorted split primes."""
    assert 1 - 2 * source.ETA < g
    price = source.coloured
    level, radius = source.D, source.R
    short = source.actual_angle(K, g) + source.two_split_angle()
    long = source.actual_angle(g, 1 - source.ETA)
    marks = tuple(source.external(K, g))
    pp = price(level, radius, radius, strong)
    unmarked = price(level, radius, g, strong)
    single = sum(weight * price(level-x, radius, radius, strong)
                 for x, weight in marks)
    ext_one = sum(weight * price(level-x, radius, g, strong)
                  for x, weight in marks)
    ext_two = sum(wx * wy * price(level-x-y, radius, radius, strong)
                  for x, wx in marks for y, wy in marks)
    both_unmarked = min(price(level, g, g, strong), pp + long*(unmarked+pp))
    only_first = min(ext_one, short*unmarked, short*pp + long*single)
    both_marked = min(ext_two, short*single)
    boxes = both_unmarked, only_first, both_marked
    total = both_unmarked + 2*only_first + both_marked
    forward = price(level, g, g, strong) + 2*ext_one + ext_two
    return tuple(v.__ceil__() for v in boxes), total.__ceil__(), forward.__ceil__()


def rebuild_base():
    sys.path[:0] = [str(HERE.parents[2] / "tools"),
                    str(HERE.parent / "evening-1202"), str(HERE.parent / "weight-part")]
    from CheckChen39GapSixStock import rough_certificate
    from Chen39CompanionInverseCertificate import companion_tails, tail_multiplier
    from OrderedCompanionCertificate import gain

    base = rough_certificate(K, source.A, MARK, GRID, True)
    tails = companion_tails(K, Q(1, 1200), 32)
    tail = tails[13]*tail_multiplier(source.A, K, K, source.D)
    ordered = gain(source.A, K, MARK, 12, 9)
    assert (base*BASE_UNIT).__floor__() == BASE_LOWER
    assert (tail*BASE_UNIT).__ceil__() == TAIL_UPPER
    assert (ordered*BASE_UNIT).__floor__() == PREFIX_LOWER


def parity_table():
    corners = ((-1, -1), (-1, 1), (1, -1), (1, 1))
    for u, w in corners:
        assert 1 + u - w - u*w == 4*int((u, w) == (1, -1))
    # Signed test: zero or negative mass is allowed in the forbidden corner.
    for a in (-1, 0, 1, 2):
        for b in (-1, 0, 1, 2):
            for c in (-2, -1, 0):
                for d in (-1, 0, 1, 2):
                    mass = (a, b, c, d)
                    mean = sum(mass)
                    mu_u = sum(m*u for m, (u, w) in zip(mass, corners))
                    mu_w = sum(m*w for m, (u, w) in zip(mass, corners))
                    joint = sum(m*u*w for m, (u, w) in zip(mass, corners))
                    assert mean + mu_u - mu_w - joint == 4*c
                    assert 3*max(-mu_u, mu_w, joint) >= mean
                    false_mass = sum(max(0, m) for m in mass[1:])
                    assert min(-mu_u, -mu_w, joint) >= mean-2*false_mass
    equal_allowed = (1, 1, 0, 1)
    assert sum(equal_allowed) == 3
    assert [sum(m*character(u, w) for m, (u, w) in zip(equal_allowed, corners))
            for character in (lambda u, w: -u, lambda u, w: w, lambda u, w: u*w)] == [1]*3


def check_progression_factors():
    """Enumerate compatible lifts, including prime powers and colliding left roots."""
    for prime_powers in (((11, 2),), ((13, 2),), ((11, 1), (13, 1))):
        modulus = prod(p**e for p, e in prime_powers)
        for j in range(prod(p for p, e in prime_powers)):
            n = 4 + 6*j
            bad = (0, -2, -6, -8, n, n+2)
            compatible = sum(1 for h in range(modulus)
                             if all(gcd(h-x, modulus) == 1 for x in bad))
            expected = prod(p**(e-1)*(p-len({x % p for x in bad})) for p, e in prime_powers)
            assert compatible == expected
            for p, _ in prime_powers:
                inv_five = pow(5, -1, p)
                for q in range(p):
                    left = (n-q, n-q+2)
                    branch_a = (q, q+2, q+6, (q+8)*inv_five) + left
                    branch_b = (q+6, q+8, q, (q+2)*inv_five) + left
                    avoids = all((q-x) % p for x in bad)
                    assert avoids == all(x % p for x in branch_a)
                    assert avoids == all(x % p for x in branch_b)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true",
                        help="also regenerate the mixed Buchstab and ordered-prefix constants")
    args = parser.parse_args()
    if args.rebuild:
        rebuild_base()
    ratio = source.C / K
    assert ratio == Q(33, 35)
    strong_base = Q(BASE_LOWER-TAIL_UPPER+PREFIX_LOWER, BASE_UNIT)
    before = ratio*strong_base
    weak_boxes, weak, weak_forward = upper_for_support(Q(".031"), False)
    strong_boxes, strong, strong_forward = upper_for_support(Q(".029"), True)
    assert weak == 16_358_706_721_343
    assert strong == 14_640_796_478_965
    debit = Q(weak+strong, 2*OUT)
    floor = ((before-debit)*OUT).__floor__()
    forward_only = ((before-Q(weak_forward+strong_forward, 2*OUT))*OUT).__floor__()
    assert debit*OUT == 15_499_751_600_154
    assert floor == 999_369_634_360
    assert forward_only == 488_682_553_931
    parity_table()
    check_progression_factors()
    print("forward base, tail, prefix (10^-12):", BASE_LOWER, TAIL_UPPER, PREFIX_LOWER)
    print("P12 lower before debit (10^-15, original unit):", (before*OUT).__floor__())
    print("weak (00, 10, 11) rounded up, then total rounded once:", weak_boxes, weak)
    print("strong (00, 10, 11) rounded up, then total rounded once:", strong_boxes, strong)
    print("using only forward 00,10,11 (10^-15), lower floor:", forward_only)
    print("joint debit (10^-15):", int(debit*OUT))
    print("G=0 same-stock lower (10^-15):", floor)
    print("signed parity-corner identities, sharp 1/3, and both-branch CRT lift counts verified")


if __name__ == "__main__":
    main()
