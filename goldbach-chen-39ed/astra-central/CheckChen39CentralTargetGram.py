"""Exact small-period checks for the two left roots and the same-point sign."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, gcd, prod


PRIMES = (11, 13, 17, 19)
PERIOD = prod(PRIMES)
DIVISORS = sorted(prod(s) for k in range(5) for s in combinations(PRIMES, k))


@cache
def factors_of_period(d):
    return tuple(p for p in PRIMES if d % p == 0)


def mobius(d):
    return (-1) ** len(factors_of_period(d))


@cache
def roots(k):
    return tuple(r for r in range(k) if r * (r + 2) % k == 0)


@cache
def ramanujan(k, residue):
    # A primitive additive sum expressed as an integer divisor sum.
    common = gcd(k, residue)
    return sum(d * mobius(k // d) for d in DIVISORS if common % d == 0)


def local(p, h):
    return p * (2 * (h % p == 0) + ((h + 2) % p == 0) + ((h - 2) % p == 0)) - 4


def vector_weight(d):
    # Three primes in one block, one in the other; truncation depths 2 and 0.
    tags = factors_of_period(d)
    i = sum(p in (11, 13, 17) for p in tags)
    j = int(19 in tags)
    if (i <= 2 and j == 0) or (i == 3 and j == 0) or (i <= 2 and j == 1):
        return mobius(d)
    return 0


def coefficients(weights):
    return {k:sum(Fraction(weights[d] * 2 ** len(factors_of_period(d // k)), d)
                  for d in DIVISORS if d % k == 0) for k in DIVISORS}


def period_checks():
    weights = {d:vector_weight(d) for d in DIVISORS}
    a = coefficients(weights)
    checks = 0
    for k in DIVISORS:
        for h in range(-35, 36):
            direct = sum(ramanujan(k, (h + x - y) % k) for x in roots(k) for y in roots(k))
            assert direct == prod(local(p, h) for p in factors_of_period(k))
            checks += 1
    squared = 0
    nonpositive_errors = 0
    for m in range(PERIOD):
        x = m * (m + 2)
        detector = sum(v for d, v in weights.items() if x % d == 0)
        count = sum(x % p == 0 for p in (11, 13, 17))
        hit = int(x % 19 == 0)
        upper = 1 - count + comb(count, 2)
        assert detector == upper - comb(count, 3) - hit * upper
        assert detector <= (gcd(x, PERIOD) == 1)
        nonpositive_errors += detector < 0
        squared += detector * detector
    gram = sum(a[k]**2 * prod(local(p, 0) for p in factors_of_period(k)) for k in DIVISORS)
    assert gram == Fraction(squared, PERIOD) and nonpositive_errors > 0
    print("CRT kernel checks", checks, "period", PERIOD, "squared mean", gram)


def squarefree_factors(n):
    tags = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return None
            tags.append(p)
        p = 3 if p == 2 else p + 2
    if n > 1:
        tags.append(n)
    return tags


def physical_check(X=10**7):
    left, right = 5 * X // 6, 7 * X // 8
    assert 10 * (right + 6) <= 9 * X and 9**25000 * X < 10**25000
    assert X**9 < 2**2000  # X^.0045 < 2.
    actual = []
    for q in range(left + 1 + (347 - left - 1) % 1050, right + 1, 1050):
        factors = [squarefree_factors(q + h) for h in (0, 2, 6, 8)]
        if any(row is None for row in factors):
            continue
        qf, vf, tf, uf = factors
        tags = qf + vf + tf + uf
        if len(qf) != 1 or len(set(tags)) != len(tags) or 5 not in uf:
            continue
        if len(vf) > 12 or len(uf) - 1 > 12 or len(vf) + len(uf) - 1 > 21:
            continue
        if len(tf) > 2 or tf[0]**250 <= X**23:
            continue
        # The first assertion proves r < X^.49998 on the whole semiprime window.
        actual.append((q, 1 if len(tf) == 2 else -1))
    count_prime = sum(sign == -1 for _,sign in actual)
    assert 0 < count_prime < len(actual)
    weights = {d:vector_weight(d) for d in DIVISORS}
    a = coefficients(weights)
    @cache
    def coefficient_at(k, residue):
        return a[k] * sum(ramanujan(k, (residue - x) % k) for x in roots(k))
    tests = 0
    first_target = 3*X//2 + 1 + (754 - 3*X//2 - 1) % 1050
    for n in range(first_target, first_target + 10*1050, 1050):
        assert n <= 2*X and n % 30 == 4 and gcd((n-347)*(n-345), 210) == 1
        for bound in (1, 52, PERIOD):
            right_mass = signed = prime_mass = 0
            for q,sign in actual:
                val = sum(coefficient_at(k, (n-q) % k) for k in DIVISORS if k <= bound)
                right_mass += val
                signed += sign * val
                prime_mass += (sign == -1) * val
                if bound == PERIOD:
                    x = (n-q)*(n-q+2)
                    assert val == sum(v for d,v in weights.items() if x%d == 0)
            assert right_mass - signed == 2 * prime_mass
            tests += 1
    print("physical X", X, "right prime endpoints", count_prime, "semiprimes", len(actual)-count_prime,
          "truncated same-target checks", tests)


if __name__ == "__main__":
    period_checks()
    physical_check()
