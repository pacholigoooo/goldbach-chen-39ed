"""Build independently checkable Pocklington/Lucas certificates for the saved rows."""

import argparse
import json
from math import gcd, prod
from pathlib import Path

from find_witnesses import fmpz
from verify_witnesses import (DIVISOR_TRIAL_BUDGET, HERE, TRIAL_LIMIT,
                              divisor_ranges, range_size, torus_power, verify)


def enough(n, minus, plus):
    first = prod(p**e for p, e in minus)
    second = prod(p**e for p, e in plus)
    size = sum(map(range_size, divisor_ranges(n, first, second)))
    return size <= DIVISOR_TRIAL_BUDGET


def select_factors(n):
    known = {-1: {}, 1: {}}
    for bits in (26, 38, 49, 58, 66, 74):
        for sign in (-1, 1):
            for factor, exponent in fmpz(n + sign).factor_smooth(bits):
                if factor.is_probable_prime():
                    known[sign][int(factor)] = exponent
            minus, plus = [sorted(known[side].items()) for side in (-1, 1)]
            candidates = [(minus, []), ([], plus), (minus, plus)]
            for left, right in candidates:
                if not enough(n, left, right):
                    continue
                left, right = left.copy(), right.copy()
                for pair in left.copy():
                    if enough(n, [p for p in left if p != pair], right):
                        left.remove(pair)
                for pair in right.copy():
                    if enough(n, left, [p for p in right if p != pair]):
                        right.remove(pair)
                return left, right
    raise ValueError(f"not enough factored structure in n±1 for {n}")


def classical_base(n, factor):
    for base in range(2, 1024):
        if pow(base, n - 1, n) == 1 and gcd(pow(base, (n - 1) // factor, n) - 1, n) == 1:
            return base
    raise ValueError(f"no Pocklington base for {n}, factor {factor}")


def lucas_base(n, square, factor):
    for seed in range(1, 1024):
        norm = seed**2 - square
        if gcd(norm, n) != 1:
            continue
        inverse = pow(norm, -1, n)
        base = [(seed**2 + square) * inverse % n, 2 * seed * inverse % n]
        if torus_power(base, n + 1, square, n) == (1, 0):
            real, imaginary = torus_power(base, (n + 1) // factor, square, n)
            if gcd(gcd(real - 1, imaginary), n) == 1:
                return base
    raise ValueError(f"no Lucas base for {n}, factor {factor}")


def make_certificates(data):
    result = {}

    def build(n):
        if n <= TRIAL_LIMIT or str(n) in result:
            return
        minus, plus = select_factors(n)
        node = {}
        if minus:
            node["minus"] = [[p, e, classical_base(n, p)] for p, e in minus]
        if plus:
            square = next(d for d in range(2, 1024) if pow(d, (n - 1) // 2, n) == n - 1)
            node["square"] = square
            node["plus"] = [[p, e, lucas_base(n, square, p)] for p, e in plus]
        for p, _ in minus + plus:
            build(p)
        result[str(n)] = node

    roots = set()
    for name in ("false", "true"):
        row = data[name]
        roots.update([row["p"], row["p"] + 2, row["q"], row["u"],
                      *row["w_factors"], *row["v_factors"], 5])
    for n in sorted(roots):
        build(n)
        print(f"built {n}", flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses", type=Path, default=HERE / "witnesses.json")
    parser.add_argument("--output", type=Path, default=HERE / "prime_certificates.json")
    args = parser.parse_args()
    data = json.loads(args.witnesses.read_text(encoding="utf-8"))
    certificates = make_certificates(data)
    verify(data, certificates)
    args.output.write_text(json.dumps(certificates, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
