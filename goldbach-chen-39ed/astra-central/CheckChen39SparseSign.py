"""Check the fully multiplicative window model and the rational moment example."""

from fractions import Fraction
from math import isqrt, prod

from CheckChen39ActualSmallPrimeSupply import (
    physical_rows, primes_through, segmented_factor_rows, squarefree_factors,
)


def continuous_moments(degree=12):
    polynomials = [[Fraction(1)], [Fraction(0), Fraction(1)]]
    for n in range(1, degree):
        next_poly = [Fraction(0)] * (n + 2)
        for j, value in enumerate(polynomials[n]):
            next_poly[j + 1] += value * Fraction(2 * n + 1, n + 1)
        for j, value in enumerate(polynomials[n - 1]):
            next_poly[j] -= value * Fraction(n, n + 1)
        polynomials.append(next_poly)
    kernel = [Fraction(0)] * (degree + 1)
    checks = 0
    for d, poly in enumerate(polynomials):
        at_seven = sum(value * 7**j for j, value in enumerate(poly))
        for j, value in enumerate(poly):
            kernel[j] += (2 * d + 1) * at_seven * value
        for k in range(d + 1):
            integral = sum(value / (j + k + 1) for j, value in enumerate(kernel) if (j + k) % 2 == 0)
            assert integral == 7**k
            checks += 1
    return checks


def main():
    x = 10**9
    primes = primes_through(isqrt(7 * x // 8 + 8))
    rows = []
    for b in (11, 311, 347, 647):
        direct = physical_rows(x, b, primes)
        assert direct == segmented_factor_rows(x, b, primes)
        rows.extend(direct)
    changed = {q + 6 for q, prime_t, _ in rows if prime_t}
    real_sum = model_sum = 0
    for q, prime_t, _ in rows:
        tf = squarefree_factors(q + 6, primes)
        assert tf is not None and len(tf) in (1, 2)
        real_value = (-1) ** len(tf)
        model_value = prod(1 if p in changed else -1 for p in tf)
        assert (real_value == -1) == prime_t
        assert model_value == 1
        real_sum += real_value
        model_sum += model_value
    assert (len(rows), len(changed), real_sum, model_sum) == (19513, 6359, 6795, 19513)
    left = [(21, Fraction(1, 4)), (28, Fraction(7, 16))]
    right = [(48, Fraction(11, 32)), (1, Fraction(1))]
    moments = []
    for degree in range(3):
        m = sum(weight * j**degree for weight, j in left)
        assert m == sum(weight * j**degree for weight, j in right)
        moments.append(str(m))
    print("right stock", len(rows), "changed primes", len(changed),
          "actual signed sum", real_sum, "model signed sum", model_sum)
    print("equal unnormalized moments", moments)
    print("exact continuous kernel moment equalities", continuous_moments())


if __name__ == "__main__":
    main()
