"""Check the two angular Hecke coefficients without approximating an angle."""

from fractions import Fraction
from math import isqrt

from CheckChen39FixedSixTheta import factors, smallest_factors


def hecke_samples(limit, gaussian):
    samples = {}
    coefficient = 4 if gaussian else 2
    for x in range(1, isqrt(limit) + 1, 2):
        for y in range(1, isqrt((limit - x * x) // coefficient) + 1, 2):
            q = x * x + coefficient * y * y
            if q % 24 != (5 if gaussian else 11):
                continue
            if gaussian:
                b = 2 * y
                angle = Fraction(x**4 - 6 * x * x * b * b + b**4, q * q)
            else:
                angle = Fraction(x * x - 2 * y * y, q)
            samples.setdefault(q, []).append(angle)
    return samples


def angular_variance(values):
    if not values:
        return None
    mean = sum(values) / len(values)
    second_character = sum(2 * x * x - 1 for x in values) / len(values)
    variance = (1 + second_character) / 2 - mean * mean
    assert variance == sum((x - mean) ** 2 for x in values) / len(values)
    return variance


def fejer(variance, degree):
    if variance is None:
        return Fraction(0)
    if variance == 0:
        return Fraction(1)
    value = 1 - 2 * variance
    previous, current = 1, value
    for _ in range(1, degree):
        previous, current = current, 2 * value * current - previous
    result = (1 - current) / (2 * degree**2 * variance)
    assert 0 <= result <= min(1, 1 / (degree**2 * variance))
    return result


def main():
    limit = 500_000
    least = smallest_factors(limit + 30)
    left = hecke_samples(limit + 6, True)
    right = hecke_samples(limit + 6, False)
    tested = both_prime = supported_composites = 0
    for q in range(5, limit + 1, 24):
        t = q + 6
        f0, f6 = factors(q, least), factors(t, least)
        if len(set(f0)) < len(f0) or len(set(f6)) < len(f6):
            continue
        variance0 = angular_variance(left.get(q, []))
        variance6 = angular_variance(right.get(t, []))
        assert (variance0 == 0) == (len(f0) == 1)
        assert (variance6 == 0) == (len(f6) == 1)
        tested += 1
        both_prime += variance0 == variance6 == 0
        supported_composites += (variance0 is not None and variance6 is not None
                                 and len(f0) + len(f6) > 2)
        if q in (12_197, 37_397, 436_397):
            print(q, "angular weights at orders 4, 8 and 16:",
                  [f"{float(fejer(variance0, m) * fejer(variance6, m)):.12g}"
                   for m in (4, 8, 16)])
    print("Squarefree pairs:", tested, "prime pairs:", both_prime,
          "represented pairs with a composite:", supported_composites)
    assert both_prime > 0 and supported_composites > 0


if __name__ == "__main__":
    main()
