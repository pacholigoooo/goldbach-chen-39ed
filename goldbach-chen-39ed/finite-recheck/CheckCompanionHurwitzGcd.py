"""Compare the companion divisor test with integer factorization on a small range."""

from fractions import Fraction
from math import gcd, prod

from CheckHeckeSquareGate import conductor_coefficient, factor, is_chen, is_prime


def radical(m):
    return prod(ell for ell, _ in factor(m))


def test_endpoint(m):
    companion = m + 2
    factors = factor(companion)
    if sum(exponent for _, exponent in factors) > 2:
        return None
    largest = factors[-1][0]
    coefficient = conductor_coefficient(radical(m))
    for ell, _ in factor(m):
        if (ell + 2) % largest == 0:
            assert ell == m
    assert (coefficient % largest == 0) == is_prime(m)
    if companion % 5 == 0 and is_prime(companion // 5):
        assert (conductor_coefficient(m) % (companion // 5) == 0) == is_prime(m)
    common = gcd(coefficient, companion)
    value = Fraction(common, companion)
    assert (value == 1) == is_prime(m)
    if not is_prime(m):
        assert common in (1, companion // largest)
        if common > 1:
            small = companion // largest
            for ell, _ in factor(m):
                if ell % 3 == 2 and (ell + 2) % small == 0:
                    k, l = (m // ell - 1) // small, (ell + 2) // small
                    assert k >= 2 and k % 2 == 0 and l % 2 == 1
                    assert ell == l * small - 2 and m == (k * small + 1) * ell
                    assert largest == k * l * small + l - 2 * k
                    break
            else:
                raise AssertionError(('missing leakage parametrization', m))
    raw_false = not is_prime(m) and conductor_coefficient(m) % largest == 0
    return value, raw_false


def check(limit=200000):
    values = {}
    exceptions = []
    for m in range(5, limit + 1, 6):
        result = test_endpoint(m)
        if result is None:
            continue
        value, raw_false = result
        values[m] = value
        if raw_false and len(exceptions) < 5:
            exceptions.append((m, factor(m), factor(m + 2), conductor_coefficient(m)))
    print(f'{len(values)} endpoints with an actual P2 companion; raw conductor false positives:', exceptions)
    for cutoff in (100, 1000, 10000, 100000):
        total = 0.0
        count = 0
        for q, left in values.items():
            right = values.get(q + 6)
            if cutoff <= q < 2 * cutoff and right is not None:
                if left != 1 or right != 1:
                    total += float(left * right)
                count += 1
        print(f'[{cutoff}, {2 * cutoff}) has {count} physical companion pairs; positive excess {total:.7g}')
    targets = (16, 1066, 2116, 3166, 4216, 5266, 6316, 7366, 8416, 9466)
    maximum = 0.0
    for n in targets:
        total = 0.0
        count = 0
        for q in range(5, n - 1, 6):
            if q in values and q + 6 in values and is_chen(n - q):
                total += float(values[q] * values[q + 6])
                count += is_prime(q) and is_prime(q + 6)
        maximum = max(maximum, total - count)
    print(f'Largest full-target first-moment excess across {len(targets)} specified n: {maximum:.7g}')

    x, n, q = 2461240, 4224166, 2109635
    t, p = q + 6, n - q
    assert n % 1050 == 16 and x + x // 2 < n <= 2 * x
    assert 5 * x < 6 * q and 8 * t <= 7 * x
    assert factor(q) == ((5, 1), (11, 3), (317, 1))
    assert factor(q + 2) == ((1321, 1), (1597, 1))
    assert factor(t + 2) == ((31, 1), (68053, 1))
    assert is_prime(t) and is_prime(p) and is_prime(p + 2)
    assert conductor_coefficient(q) % 1597 == 0 and conductor_coefficient(t) % 68053 == 0
    assert conductor_coefficient(radical(q)) % 1597 != 0
    print(f'Raw double divisibility accepts false q={q} at n={n}, X={x}; '
          'the radical test rejects it. Both companions and the Chen left endpoint pass.')


if __name__ == '__main__':
    check()
