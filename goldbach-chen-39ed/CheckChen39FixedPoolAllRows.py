"""Certify same-target prime left centers in every original row."""
from argparse import ArgumentParser
from fractions import Fraction
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd
from pathlib import Path

from CheckChen39FiniteRightWheel import BASE, FILES, prime_numbers

place = Path(__file__).resolve().parent
spec = spec_from_file_location("pool_moments", place / "队员进展" / "CheckFixedChenPoolM105.py")
moments = module_from_spec(spec)
spec.loader.exec_module(moments)


def check_pools(size):
    # All endpoints within one bank agree at primes dividing 1050.
    assert all(any(gcd((b - q) * (b - q + 2), 1050) == 1 for q in FILES)
               for b in range(4, 1050, 6))
    for row, filename in FILES.items():
        rights = [int(line) for line in (BASE / filename).read_text().splitlines()]
        assert len(set(rights)) == len(rights) and all(q % 1050 == row for q in rights)
        witnesses = {}
        for p in prime_numbers(2 * size):
            if p <= 7:
                continue
            cost = [0] * p
            for q in rights:
                cost[q % p] += 1
                cost[(q - 2) % p] += 1
            a = min(range(p), key=cost.__getitem__)
            witnesses[p] = a
            rights = [q for q in rights if (a-q) % p and (a-q+2) % p]
        assert all((a-q) % p and (a-q+2) % p for q in rights[:size]
                   for p, a in witnesses.items())
        print(f"bank {row}: {len(rights)} compatible right pairs", flush=True)
        if len(rights) < size:
            raise ValueError(f"bank {row} cannot supply the requested {size} by this choice")


def prove_ratio(size, degree, threshold):
    moments.CENTERS = size
    moments.moment.cache_clear()
    basis = [(a, b) for b in range(degree // 2 + 1) for a in range(degree + 1 - 2*b)]
    den = [[moments.moment(size, a+c, b+d) for c, d in basis] for a, b in basis]
    num = [[moments.marginal_entry(a, b, c, d) for c, d in basis] for a, b in basis]
    diff = [[v - threshold*w for v, w in zip(nr, dr)] for nr, dr in zip(num, den)]
    _, vector = moments.positive_vector(diff)
    ratio = moments.quadratic_form(num, vector) / moments.quadratic_form(den, vector)
    assert ratio > threshold
    print(f"proved M_{size} > {threshold}, witness gives {float(ratio):.9f}", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=260)
    parser.add_argument("--degree", type=int, default=9)
    parser.add_argument("--threshold", type=Fraction)
    args = parser.parse_args()
    check_pools(args.size)
    if args.threshold is not None:
        prove_ratio(args.size, args.degree, args.threshold)


if __name__ == "__main__":
    main()
