"""Exact finite right-list energy on the residue 647 modulo 1050."""

import argparse
from fractions import Fraction
from math import isqrt


def primes_up_to(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes(1 + (limit - p * p) // p)
    return [i for i, flag in enumerate(flags) if flag]


def factors(n, primes):
    result = []
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            result.append(p)
            n //= p
    if n > 1:
        result.append(n)
    return result


def convolution(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                result[i + j] += a * b
    return result


def energy(scale, cutoff, order):
    wheel, residue = 1050, 647
    first = (84 * scale // 100 - residue) // wheel + 1
    last = (86 * scale // 100 - residue) // wheel
    group_size = (4 * scale + wheel - 1) // wheel + 5
    primes = primes_up_to(isqrt(86 * scale // 100 + 8))
    model, actual = set(), set()
    for u in range(first, last + 1):
        q = residue + wheel * u
        fq, f2, f6, f8 = (factors(q + j, primes) for j in (0, 2, 6, 8))
        if any(7 < p <= cutoff for fs in (fq, f2, f6, f8) for p in fs):
            continue
        model.add(u)
        if len(fq) == len(f6) == 1 and len(f2) <= 2 and len(f8) <= 2:
            actual.add(u)
    if not actual:
        raise ValueError("The selected finite interval has no true right point passing the cutoff.")
    weights = [len(model) * (u in actual) - len(actual) * (u in model)
               for u in range(first, last + 1)]
    coefficients = [1]
    for _ in range(order):
        coefficients = convolution(coefficients, weights)
    wrapped = [0] * min(len(coefficients), group_size)
    for index, coeff in enumerate(coefficients):
        wrapped[index % group_size] += coeff
    assert sum(weights) == sum(wrapped) == 0
    value = Fraction(group_size * sum(c * c for c in wrapped),
                     (len(actual) * len(model)) ** (2 * order))
    return group_size, len(model), len(actual), value


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, default=20_000_000)
    parser.add_argument("--cutoff", type=int, default=17)
    parser.add_argument("--order", type=int, default=3)
    args = parser.parse_args()
    if args.scale < 800 or args.cutoff < 0 or args.order < 1:
        parser.error("Require scale >= 800, cutoff >= 0 and order >= 1.")
    size, model_count, actual_count, value = energy(args.scale, args.cutoff, args.order)
    print(f"M={size} model={model_count} actual={actual_count}")
    print(f"E_{args.order}={value} ({float(value):.9g})")
