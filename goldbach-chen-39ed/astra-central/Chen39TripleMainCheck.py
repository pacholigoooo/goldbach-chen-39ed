"""Check the fixed common-u window and the normalization of its two triple masses."""

import argparse
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from math import fsum, isqrt, log

from Chen39RightParityCensus import primes_up_to


def singular_interval(cutoff):
    if cutoff < 7:
        raise ValueError("The Euler product cutoff must be at least seven.")
    primes = [p for p in primes_up_to(cutoff) if p >= 7]
    bounds = []
    for rounding in (ROUND_FLOOR, ROUND_CEILING):
        with localcontext() as ctx:
            ctx.prec, ctx.rounding = 35, rounding
            value = Decimal(225) / 32
            for p in primes:
                value = value * ((p - 3) * p * p) / ((p - 1) ** 3)
            if rounding == ROUND_FLOOR:
                # 1 - local_factor = 3/(p-1)^2 + 2/(p-1)^3.
                # The sum over all omitted integers is at most 4/(cutoff-1).
                value = value * (cutoff - 5) / (cutoff - 1)
            bounds.append(value)
    return tuple(bounds)


def roots_for_form(primes, slope, offset):
    return [(p, (-offset * pow(slope, -1, p)) % p)
            for p in primes if slope % p]


def form_mask(lo, hi, slope, offset, roots):
    flags = bytearray(b"\x01") * (hi - lo + 1)
    for p, root in roots:
        if p * p > slope * hi + offset:
            break
        first_u = max(lo, -((offset - p * p) // slope))
        start = first_u + (root - first_u) % p
        if start <= hi:
            flags[start - lo::p] = b"\x00" * ((hi - start) // p + 1)
    for u in range(lo, min(hi + 1, -((offset - 2) // slope))):
        flags[u - lo] = 0
    return int.from_bytes(flags, "little")


def locations(bit_rows, block_size, start):
    rows = bit_rows.to_bytes(block_size, "little")
    position = rows.find(b"\x01")
    while position >= 0:
        yield start + position
        position = rows.find(b"\x01", position + 1)


def measure(scale, block, cross_check=False):
    if scale < 240 or block <= 0:
        raise ValueError("Use X >= 240 and a positive block size.")
    lo = (5 * scale // 6 + 8) // 5
    hi = (7 * scale // 8 + 2) // 5
    if hi <= lo:
        raise ValueError("The common physical window is empty.")
    primes = primes_up_to(isqrt(5 * hi + 4))
    forms = [(1, 0), (5, -2), (5, -8), (5, 4)]
    roots = [roots_for_form(primes, a, b) for a, b in forms]
    totals = [0, 0]
    partial_masses = [[], []]
    intersection = 0
    if cross_check:
        # Independent exact primality implementation for the small check scales.
        from sympy import isprime
    for start in range(lo + 1, hi + 1, block):
        end = min(start + block - 1, hi)
        masks = [form_mask(start, end, a, b, rows) for (a, b), rows in zip(forms, roots)]
        core = masks[0] & masks[1]
        arms = [core & masks[2], core & masks[3]]
        intersection += (arms[0] & arms[1]).bit_count()
        for index, (bits, offset) in enumerate(zip(arms, (-8, 4))):
            witnesses = list(locations(bits, end - start + 1, start))
            if cross_check:
                expected = [u for u in range(start, end + 1)
                            if isprime(u) and isprime(5 * u - 2) and isprime(5 * u + offset)]
                if expected != witnesses:
                    raise AssertionError(f"Prime triples disagree for arm {index} in [{start}, {end}].")
            totals[index] += len(witnesses)
            partial_masses[index].append(fsum(log(u) * log(5 * u - 2) * log(5 * u + offset)
                                               for u in witnesses))
    return hi - lo, totals, intersection, [fsum(values) for values in partial_masses]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scales", type=int, nargs="+")
    parser.add_argument("--block", type=int, default=1_000_000)
    parser.add_argument("--cutoff", type=int, default=100_000)
    parser.add_argument("--cross-check", action="store_true")
    options = parser.parse_args()
    lower, upper = singular_interval(options.cutoff)
    print("singular constant interval", lower, upper)
    print("X H count_A count_B intersection mass_A/H mass_B/H")
    for scale in options.scales:
        length, counts, overlap, masses = measure(scale, options.block, options.cross_check)
        print(scale, length, *counts, overlap, *(f"{mass / length:.9f}" for mass in masses))


if __name__ == "__main__":
    main()
