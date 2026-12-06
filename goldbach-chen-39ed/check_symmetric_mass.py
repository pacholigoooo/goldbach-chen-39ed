"""Certify a finite lower bound for the square-sieved 39ed weight using integers."""

import argparse
from array import array
from fractions import Fraction
from math import isqrt

from check_chen_window import trial_factors


def log_floor(n):
    return n.bit_length() - 1


def local_weights(top):
    """Lower bounds on the prime/semiprime contribution in units of (2/3)^3."""
    end = top + 8
    smallest = array("I", range(end + 1))
    for p in range(2, isqrt(end) + 1):
        if smallest[p] == p:
            for m in range(p * p, end + 1, p):
                if smallest[m] == m:
                    smallest[m] = p

    weights = [0] * (top + 7)
    for t in range(2, len(weights)):
        if smallest[t] != t:
            continue
        m = t + 2
        p = smallest[m]
        if m == p:
            component = log_floor(m) ** 2
        else:
            b = m // p
            if smallest[b] != b or p == b:
                continue
            component = 2 * log_floor(p) * log_floor(b)
        weights[t] = log_floor(t) * component
    return weights


def direct_weight(n):
    if len(trial_factors(n)) != 1:
        return 0
    factors = trial_factors(n + 2)
    if len(factors) == 1:
        return log_floor(n) * log_floor(factors[0]) ** 2
    if len(factors) == 2 and factors[0] != factors[1]:
        return 2 * log_floor(n) * log_floor(factors[0]) * log_floor(factors[1])
    return 0


def convolve(left, right):
    top = len(left) - 1
    largest = (top + 1) * max(left) * max(right)
    width = max(1, (largest.bit_length() + 7) // 8)

    def encode(items):
        return int.from_bytes(b"".join(x.to_bytes(width, "little") for x in items), "little")

    # Every product coefficient is below 256**width, including those above top.
    product = encode(left) * encode(right)
    raw = product.to_bytes((2 * top + 1) * width, "little")
    return lambda n: int.from_bytes(raw[n * width:(n + 1) * width], "little")


def check(top):
    weights = local_weights(top)
    direct = [direct_weight(t) for t in range(min(top + 7, 4096))]
    if weights[:len(direct)] != direct:
        raise ArithmeticError("factor sieve and independent trial division differ")
    left = weights[:top + 1]
    right = [weights[q] * weights[q + 6] for q in range(top + 1)]
    coefficient = convolve(left, right)
    samples = set(range(min(top + 1, 513))) | {top // 2, 3 * top // 4, top - 1, top}
    for n in samples:
        if coefficient(n) != sum(left[n - q] * right[q] for q in range(n + 1)):
            raise ArithmeticError(f"integer convolution differs from direct sum at {n}")

    x = top // 2
    missing, window_count, minimum = [], 0, None
    for n in range(4, top + 1, 6):
        # log t > (2/3)*floor(log2 t) for t>=2. Multiply all denominators out.
        numerator = 2**11 * coefficient(n) * log_floor(n + 8) ** 2
        denominator = 48 * (n + 9) * 3**11
        if numerator <= denominator:
            missing.append(n)
        if x + x // 2 + 1 <= n <= 2 * x:
            window_count += 1
            if minimum is None or numerator * minimum[1] < minimum[0] * denominator:
                minimum = (numerator, denominator, n)
    print(f"Checked all {len(range(4, top + 1, 6))} eligible targets through {top}.")
    print(f"The sufficient mass threshold was missed by this lower bound at {len(missing)} targets.")
    print("Targets through the final miss:", missing if len(missing) <= 40 else missing[-25:])
    if minimum:
        num, den, n = minimum
        print(f"X={x}, window targets={window_count}, minimum certified ratio={Fraction(num, den)}, n={n}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("top", type=int)
    args = parser.parse_args()
    if args.top < 8:
        parser.error("top must be at least 8")
    check(args.top)
