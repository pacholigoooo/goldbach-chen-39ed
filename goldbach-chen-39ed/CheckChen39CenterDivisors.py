"""Check the exact center identities on physical divisors, including the two signs."""

from collections import Counter
from math import gcd, isqrt


def factor_table(limit):
    smallest = list(range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if smallest[prime] == prime:
            for value in range(prime * prime, limit + 1, prime):
                if smallest[value] == value:
                    smallest[value] = prime
    factors = [()] * (limit + 1)
    for value in range(2, limit + 1):
        prime = smallest[value]
        factors[value] = (prime,) + factors[value // prime]
    return factors


def center_check(limit=40_000):
    factors = factor_table(limit + 8)
    cases = Counter()
    switched = 0
    detected = set()
    for q in range(5, limit + 1):
        t = q + 6
        primes = factors[q] + factors[t]
        if gcd(q, 6) != 1 or len(primes) != len(set(primes)):
            continue
        m = q * t
        sign = (-1) ** len(primes)
        # The folded identity is a polynomial identity in the prime logs.
        # Assign integer weights to the prime variables and clear denominators.
        prime_weight = {p: p.bit_length() ** 2 + p % 17 for p in primes}
        a = sum(prime_weight[p] for p in factors[q])
        b = sum(prime_weight[p] for p in factors[t])
        total_log = a + b
        denom = a * b * total_log
        divisor_data = [(1, 0, 1)]
        for prime in primes:
            divisor_data += [
                (d * prime, z + prime_weight[prime], -mu)
                for d, z, mu in divisor_data
            ]
        total = 0
        for d, z, mu in divisor_data:
            if d * d >= m:
                continue
            assert d <= q
            weight = (
                total_log * (a - z) * (b - z)
                if sign == 1 else a * b * (total_log - 2 * z)
            )
            total += mu * weight
            if q - 8 * isqrt(q) < d < q:
                h = q + 3 - d
                k, rem = divmod(h * h - 9, d)
                assert rem == 0 and k > 0 and k % 8 == 0
                assert k * q == (h - 3) * (h + 3 + k)
                assert k * t == (h + 3) * (h - 3 + k)
                assert h * h + h >= q + 12
                if q % 6 == 5:
                    assert k % 3 == 1 or k % 9 == 0
                switched += 1
        double_prime = len(factors[q]) == len(factors[t]) == 1
        assert total == denom * double_prime, (q, total, denom)
        cases[sign, double_prime] += 1
        if total and len(factors[q + 2]) <= 2 and len(factors[q + 8]) <= 2:
            detected.add(q)

    def chen(x):
        return len(factors[x]) == 1 and len(factors[x + 2]) <= 2

    targets = 0
    for n in range(4, 1601, 6):
        by_weight = {q for q in detected if q <= n and chen(n - q)}
        direct = {q for q in range(n + 1) if chen(q) and chen(q + 6) and chen(n - q)}
        assert direct == by_weight
        targets += 1
    print("Physical q by (Mobius sign, double prime):", sorted(cases.items()))
    print("Switched divisor incidences:", switched)
    print("Complete small target comparisons:", targets)


if __name__ == "__main__":
    center_check()
