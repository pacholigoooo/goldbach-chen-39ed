"""Count actual shared Chen summands on the 39ed window using exact integers."""

import argparse
from array import array
from collections import Counter
from fractions import Fraction
from math import isqrt, lcm


def chen_table(last):
    """A prime p counts when p+2 is prime or a product of two primes, including a square."""
    limit = last + 2
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            start = p * p
            prime[start::p] = bytes((limit - start) // p + 1)
    primes = [n for n in range(2, limit + 1) if prime[n]]
    almost = prime.copy()
    for i, p in enumerate(primes):
        if p * p > limit:
            break
        for j in range(i, len(primes)):
            product = p * primes[j]
            if product > limit:
                break
            almost[product] = 1
    return bytearray(prime[p] and almost[p + 2] for p in range(last + 1))


def packed_convolution(maximum, left, right):
    # Each base-256**width digit counts at most maximum+1 pairs with a given sum.
    # A product in Python's unbounded integers therefore has no carries between coefficients.
    width = max(1, ((maximum + 1).bit_length() + 7) // 8)

    def polynomial(support):
        digits = bytearray((maximum + 1) * width)
        for n in support:
            digits[n * width] = 1
        return int.from_bytes(digits, "little")

    product = polynomial(left) * polynomial(right)
    data = product.to_bytes((2 * maximum + 1) * width, "little")

    def coefficient(n):
        return int.from_bytes(data[n * width:(n + 1) * width], "little")

    return coefficient


def trial_factors(n):
    factors = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 1
    if n > 1:
        factors.append(n)
    return factors


def check_small():
    top = 256
    direct = [len(trial_factors(p)) == 1 and len(trial_factors(p + 2)) <= 2
              for p in range(top + 7)]
    if list(chen_table(top + 6)) != direct:
        raise ArithmeticError("Chen sieve disagrees with trial division")
    left = [p for p in range(top + 1) if direct[p]]
    right = [q for q in left if direct[q + 6]]
    coefficient = packed_convolution(top, left, right)
    for n in range(top + 1):
        expected = sum(direct[n - q] for q in right if q <= n)
        if coefficient(n) != expected:
            raise ArithmeticError(f"Incorrect convolution coefficient at {n}")


def check_factor_table(chen):
    # This verification determines Omega(p+2) via its least divisor instead of prime products.
    limit = len(chen) + 1
    least = array("I", [0]) * (limit + 1)
    for d in range(2, isqrt(limit) + 1):
        if least[d] == 0:
            for multiple in range(d * d, limit + 1, d):
                if least[multiple] == 0:
                    least[multiple] = d
    for p, flag in enumerate(chen):
        m = p + 2
        expected = p >= 2 and least[p] == 0 and (least[m] == 0 or least[m // least[m]] == 0)
        if flag != expected:
            raise ArithmeticError(f"Factorizations disagree at {p}")


def prefix_check(top, left, right, coefficient):
    # OR of translates checks existence without using the packed polynomial product.
    packed = bytearray(top // 8 + 1)
    for p in left:
        packed[p // 8] |= 1 << (p % 8)
    left_bits = int.from_bytes(packed, "little")
    size = max(0, (top - 4) // 6 + 1)
    missing_bits = (((1 << (6 * size)) - 1) // 63) << 4
    for q in right:
        if q >= missing_bits.bit_length():
            break
        missing_bits &= ~(left_bits << q)
    bit_misses = []
    while missing_bits:
        first = missing_bits & -missing_bits
        bit_misses.append(first.bit_length() - 1)
        missing_bits ^= first
    missing = [n for n in range(4, top + 1, 6) if coefficient(n) == 0]
    if bit_misses != missing:
        raise ArithmeticError("Bitset coverage and multiplicity computation disagree")
    interval = f"4..{top}" if size else f"through {top}"
    noun = "failure" if len(missing) == 1 else "failures"
    print(f"Prefix {interval}: {size} eligible, {len(missing)} {noun}")
    if missing:
        print("Failure values:" if len(missing) <= 50 else "First 25 and last failure:",
              missing if len(missing) <= 50 else missing[:25] + [missing[-1]])


def measure(x, chen, scale=None, prefix=False, moment_degree=None):
    top = 2 * x
    left = [p for p in range(top + 1) if chen[p]]
    right = [q for q in left if chen[q + 6]]
    if scale is not None:
        left = [p for p in left if scale < p <= 2 * scale and p % 5 not in (0, 3)]
        right = [q for q in right if scale < q <= 2 * scale]
    coefficient = packed_convolution(top, left, right)
    lower = x + x // 2 + 1
    start = lower + (4 - lower) % 6
    left_set = set(left)
    mode = "all genuine representations" if scale is None else f"balanced at N={scale}, left clean at 5"
    print(f"X={x}, window=[{lower},{top}], {mode}")
    header = "mod30   targets  failures  min_R    sum_R       sum_R2  collision_bound"
    print(header if moment_degree is None else f"{header}  degree_{moment_degree}_bound")
    total = Counter()
    missing = set()
    for residue in (4, 10, 16, 22, 28):
        first = start + (residue - start) % 30
        counts = Counter()
        min_target = None
        minimum = None
        for n in range(first, top + 1, 30):
            count = coefficient(n)
            counts[count] += 1
            if count == 0:
                missing.add(n)
            if minimum is None or count < minimum:
                minimum, min_target = count, n
        if minimum is not None:
            # Check the worst target in each residue by enumerating individual witnesses.
            expected = sum(q <= min_target and min_target - q in left_set for q in right)
            if minimum != expected:
                raise ArithmeticError(f"Incorrect minimum count at {min_target}")
        total.update(counts)
        print_row(str(residue), counts, moment_degree)
    print_row("all", total, moment_degree)
    if prefix:
        prefix_check(top, left, right, coefficient)
    return missing


def polynomial_bound(histogram, degree):
    """Minimize sum P(R)^2 with P(0)=1. Verify the rational certificate at every fiber."""
    positive = [r for r in histogram if r > 0]
    if degree >= len(positive):
        # The product of (1 - x/r) over positive support vanishes at every nonzero R.
        return histogram[0]
    moments = [sum(count * r**k for r, count in histogram.items()) for k in range(2 * degree + 1)]
    # The normal equations have a positive definite Gram matrix on x,...,x^degree.
    matrix = [
        [Fraction(moments[i + j]) for j in range(1, degree + 1)] + [-Fraction(moments[i])]
        for i in range(1, degree + 1)
    ]
    for col in range(degree):
        pivot = matrix[col][col]
        for row in range(col + 1, degree):
            factor = matrix[row][col] / pivot
            for j in range(col + 1, degree + 1):
                matrix[row][j] -= factor * matrix[col][j]
    weights = [Fraction(0)] * degree
    for i in reversed(range(degree)):
        tail = sum(matrix[i][j] * weights[j] for j in range(i + 1, degree))
        weights[i] = (matrix[i][-1] - tail) / matrix[i][i]
    denom = lcm(*(w.denominator for w in weights))
    coefficients = [denom] + [int(w * denom) for w in weights]
    total = 0
    for r, count in histogram.items():
        value = 0
        for coeff in reversed(coefficients):
            value = value * r + coeff
        total += count * value**2
    bound = total // denom**2
    if bound < histogram[0]:
        raise ArithmeticError("Polynomial certificate below the actual failure count")
    return bound


def print_row(label, histogram, moment_degree=None):
    size = histogram.total()
    pairs = sum(count * frequency for count, frequency in histogram.items())
    collisions = sum(count * count * frequency for count, frequency in histogram.items())
    # Fiberwise Cauchy–Schwarz: the number of hits is at least ceil(pairs**2/collisions).
    min_hits = (pairs * pairs + collisions - 1) // collisions if collisions else 0
    if size - min_hits < histogram[0]:
        raise ArithmeticError("Collision bound below the actual failure count")
    minimum = str(min(histogram)) if size else "-"
    row = (f"{label:>5} {size:9} {histogram[0]:9} {minimum:>6} {pairs:8} "
           f"{collisions:12} {size - min_hits:16}")
    if moment_degree is not None:
        bound = polynomial_bound(histogram, moment_degree)
        if moment_degree > 0 and bound > size - min_hits:
            raise ArithmeticError("Polynomial bound exceeds the degree-one collision bound")
        row += f" {bound:15}"
    print(row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("X", type=int, help="left endpoint of the original dyadic interval")
    parser.add_argument("--prefix", action="store_true",
                        help="also enumerate failures up to 2X and cross-check the full "
                             "factor table and the zero set by independent integer algorithms")
    parser.add_argument("--compare-balanced", action="store_true",
                        help="also test both summands in (N,2N] at N=floor(3X/5) and "
                             "N=ceil(4X/7), excluding factors 5 in p and p+2")
    parser.add_argument("--moment-degree", type=int, metavar="K",
                        help="certify a bound for failures using exact moments up to degree 2K")
    args = parser.parse_args()
    if args.X < 1:
        parser.error("X must be a positive integer")
    if args.moment_degree is not None and args.moment_degree < 0:
        parser.error("K must be nonnegative")
    check_small()
    table = chen_table(2 * args.X + 6)
    if args.prefix:
        check_factor_table(table)
    missing = measure(args.X, table, prefix=args.prefix, moment_degree=args.moment_degree)
    if args.compare_balanced:
        scales = dict.fromkeys([3 * args.X // 5, (4 * args.X + 6) // 7])
        shared_misses = set.intersection(*(
            measure(args.X, table, n, moment_degree=args.moment_degree) for n in scales))
        print("Missing in every tested block:", len(shared_misses))
        for n in sorted(shared_misses - missing)[:5]:
            q = next(q for q in range(n + 1) if table[q] and table[q + 6] and table[n - q])
            print(f"  unrestricted witness for {n}: p={n-q}, q={q}, q+6={q+6}")


if __name__ == "__main__":
    main()
