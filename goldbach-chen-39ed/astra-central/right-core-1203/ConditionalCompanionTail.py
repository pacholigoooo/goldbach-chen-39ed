"""Outward Richert caps for the fixed .0245 two-bin companion sieve."""

import argparse
import json
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "evening-1202"))
from JointHighCompanions import D, UNITS, inverse_upper, log_up, pack, unpack


A, C, B, Y = map(Q, (".092", ".0045", ".0245", ".0815"))
STEP = Q(1, 4000)
OUTPUT = 10**18
LEVEL_MARGIN = Q(".0001")
MOMENTS = tuple(
    (Q(cutoff), degree)
    for cutoff, degree in (
        (".175", 2), (".195", 2), (".21", 2), (".225", 2),
        (".23", 1), (".25", 1), (".28", 1), (".32", 1),
        (".37", 1), (".15", 3),
    )
)


@cache
def harmonic_cells(lower, upper):
    count = int((upper - lower) / STEP)
    assert lower + count * STEP == upper
    return tuple(log_up(lower + j * STEP, lower + (j + 1) * STEP)
                 for j in range(count))


def convolution(factors):
    """Coefficients of the product of powers of nonnegative polynomials."""
    active = [(row, degree) for row, degree in factors if degree]
    width = (sum(degree * sum(row).bit_length()
                 for row, degree in active) + 8) // 8
    product = 1
    length = 1
    for row, degree in active:
        product *= pack(row, width)**degree
        length += degree * (len(row) - 1)
    return unpack(product, width, length)


@cache
def marker_moment(rough, cutoff, degree):
    row = harmonic_cells(rough, cutoff)
    weighted = tuple(
        (mass * (1 - (rough + j * STEP) / cutoff)).__ceil__()
        for j, mass in enumerate(row)
    )
    return convolution(((weighted, degree),))


@cache
def sieve_price(rough, marked_sum):
    return (UNITS * inverse_upper(A, C, D - marked_sum, rough)).__ceil__()


@cache
def priced_moment(rough, cutoff, degree):
    """All translated moment numerators from one nonnegative convolution."""
    moment = marker_moment(rough, cutoff, degree)
    last_prefix = ((D - LEVEL_MARGIN - degree * cutoff) / STEP).__ceil__() - 1
    offset = degree * (int(rough / STEP) + 1)
    prices = [sieve_price(rough, (offset + j) * STEP)
              for j in range(last_prefix + len(moment))]
    width = ((sum(moment) * max(prices)).bit_length() + 7) // 8
    combined = pack(reversed(moment), width) * pack(prices, width)
    coefficients = unpack(combined, width, len(moment) + len(prices) - 1)
    return tuple(coefficients[len(moment) - 1:])


def subset_floor(order, prefix_lower, rough, cutoff, degree):
    """Lower elementary symmetric moment at fixed total Richert weight."""
    maximum = 1 - rough / cutoff
    normalized = (order - (1 - prefix_lower) / cutoff) / maximum
    if normalized <= 0:
        return Q(0)
    whole = normalized.__floor__()
    return maximum**degree * (
        comb(whole, degree) + (normalized - whole) * comb(whole, degree - 1)
    )


@cache
def known_prefix(low_count, middle_count):
    return convolution(((harmonic_cells(C, B), low_count),
                        (harmonic_cells(B, Y), middle_count)))


@cache
def prefix_prices(r0, low_count, middle_count=None):
    """Return the plain and improved rational caps per unit inverse mother mass.

    None leaves the middle count unrestricted. An integer exact middle count
    extracts all those real labels and sifts the residual companion past Y.
    """
    exact = middle_count is not None
    middle_count = middle_count if exact else 0
    known = low_count + middle_count
    first = low_count * C + middle_count * B
    rough = Y if exact else B
    assert low_count * B + middle_count * Y + LEVEL_MARGIN < D
    prefix = known_prefix(low_count, middle_count)
    normalizer = UNITS**known * factorial(low_count) * factorial(middle_count)
    plain = improved = Q(0)
    for index, mass in enumerate(prefix):
        if not mass:
            continue
        lower = first + index * STEP
        upper = lower + known * STEP
        original = Q(sieve_price(rough, upper), UNITS)
        best = original
        for cutoff, degree in MOMENTS:
            if upper + degree * cutoff + LEVEL_MARGIN >= D:
                continue
            minimum = subset_floor(r0 - known, lower, rough, cutoff, degree)
            if not minimum:
                continue
            upper_index = int(upper / STEP)
            total = priced_moment(rough, cutoff, degree)[upper_index]
            candidate = Q(total, UNITS**(degree + 1) * factorial(degree)) / minimum
            best = min(best, candidate)
        prefix_mass = Q(mass, normalizer)
        plain += prefix_mass * original
        improved += prefix_mass * best
    return plain, improved


@cache
def richert_caps(r0=10):
    """Return the five caps m=0,...,4, rounded up in units of 10^-18."""
    return tuple((OUTPUT * prefix_prices(r0, m)[1]).__ceil__() for m in range(5))


def exact_middle_cap(m, h, r0=10):
    """Return the plain and improved exact-middle caps, rounded up at 10^-18."""
    return tuple((OUTPUT * v).__ceil__() for v in prefix_prices(r0, m, h))


def export_caps(path, orders, max_low, max_middle, cap):
    """Write only outward moment caps. Null denotes a modulus outside the level."""
    payload = dict(
        units=OUTPUT, a=str(A), c=str(C), B=str(B), Y=str(Y), step=str(STEP),
        cap=cap, orders={},
    )
    for order in orders:
        unrestricted = list(richert_caps(order)[:max_low + 1])
        exact = []
        for m in range(max_low + 1):
            row = []
            for h in range(min(max_middle, cap - m) + 1):
                if m * B + h * Y + LEVEL_MARGIN >= D:
                    row.append(None)
                else:
                    row.append(exact_middle_cap(m, h, order)[1])
            exact.append(row)
        payload["orders"][str(order)] = dict(unrestricted=unrestricted, exact=exact)
    path.write_text(json.dumps(payload, separators=(",", ":")) + "\n",
                    encoding="utf-8")


def original_cover_saving(caps):
    path = Path(__file__).resolve().parents[1] / "evening-1202" / "Total21Cells.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    assert data["units"] == OUTPUT
    saving = 0
    for low_v, low_u, directions in data["directions"]:
        symmetry = 1 if low_v == low_u else 2
        for side, low, other in ((0, low_v, low_u), (1, low_u, low_v)):
            if other >= len(caps):
                continue
            for row, thresholds in enumerate(directions[side]):
                for i, threshold in enumerate(thresholds):
                    mother = data["mother_upper"][row][low][i]
                    old = data["other_upper"][other][threshold]
                    saving += symmetry * mother * max(0, old - caps[other])
    return Q(saving, OUTPUT**2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--r0", type=int, default=10)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--exact-middle", type=int, nargs=2, metavar=("M", "H"))
    mode.add_argument("--export", type=Path)
    parser.add_argument("--orders", type=int, nargs="+", default=[10, 11, 12])
    parser.add_argument("--cap", type=int, default=12)
    parser.add_argument("--max-low", type=int, default=12)
    parser.add_argument("--max-middle", type=int, default=12)
    args = parser.parse_args()
    if args.export is not None:
        if not 0 <= args.max_low <= args.cap or args.max_middle < 0:
            parser.error("require 0 <= max-low <= cap and max-middle >= 0")
        export_caps(args.export, args.orders, args.max_low, args.max_middle, args.cap)
        print("Wrote Richert caps:", args.export)
    elif args.exact_middle is None:
        caps = richert_caps(args.r0)
        print("Richert caps / 10^18:", *caps)
        if args.r0 == 10:
            saving = (OUTPUT * original_cover_saving(caps)).__floor__()
            print("Original two-bin saving / 10^18:", saving)
            assert saving > 388920321840000
    else:
        print("Exact-middle plain, Richert / 10^18:",
              *exact_middle_cap(*args.exact_middle, r0=args.r0))
