"""Find the smallest globally exact right-endpoint modulus in two existing finite windows."""

from argparse import ArgumentParser
from array import array
from collections import Counter
from math import gcd, isqrt


WINDOWS = {'18m': (6_200_003, 11_999_999, 5522), '100m': (84_166_667, 87_499_991, 2037)}
MODULUS_LIMIT = 100_000


def prime_table(limit):
    prime = bytearray(b'\1') * (limit + 1)
    prime[:2] = b'\0\0'
    for r in range(2, isqrt(limit) + 1):
        if prime[r]:
            n = (limit - r * r) // r + 1
            prime[r*r::r] = b'\0' * n
    return prime


def trial_factors(m, primes):
    factors = []
    for p in primes:
        if p * p > m:
            break
        if m % p:
            continue
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        factors.append((p, e))
    if m > 1:
        factors.append((m, 1))
    return factors


def segmented_axis(base, length, primes, need_coefficient):
    rest = array('I', range(base, base + 6 * length, 6))
    omega = bytearray(length)
    coefficients = array('Q', [1]) * length if need_coefficient else None
    for p in primes:
        if p <= 3:
            continue
        first = -base * pow(6, -1, p) % p
        for j in range(first, length, p):
            value = rest[j]
            power = 1
            while value % p == 0:
                value //= p
                power *= p
                omega[j] += 1
            rest[j] = value
            if need_coefficient:
                local = power if p % 3 == 1 else power + 2 * ((power - 1) // (p - 1))
                coefficients[j] *= local
    for j, r in enumerate(rest):
        if r > 1:
            omega[j] += 1
            if need_coefficient:
                coefficients[j] *= r if r % 3 == 1 else r + 2
    return omega, coefficients


def relevant_divisors(m, primes):
    divisors = [1]
    for p, e in trial_factors(m, primes):
        previous = list(divisors)
        power = 1
        for _ in range(e):
            power *= p
            if power > MODULUS_LIMIT:
                break
            divisors.extend(d * power for d in previous if d * power <= MODULUS_LIMIT)
    return divisors


def local_scan(lo, hi, primes):
    count = (hi - lo) // 6 + 1
    omega, coeff = segmented_axis(lo, count + 1, primes, True)
    companions, _ = segmented_axis(lo + 2, count + 1, primes, False)
    histogram = Counter()
    eligible = true = 0
    for j in range(count):
        if companions[j] > 2 or companions[j+1] > 2:
            continue
        q = lo + 6 * j
        eligible += 1
        first, second = coeff[j] - q - 2, coeff[j+1] - q - 8
        assert (first == 0) == (omega[j] == 1) and (second == 0) == (omega[j+1] == 1)
        if first == second == 0:
            true += 1
        else:
            histogram[gcd(first, second)] += 1
    return count, eligible, true, histogram


def direct_defect(m, primes):
    # A = id * h with h(p^e)=1-chi_{-3}(p). Only entirely inert divisors contribute.
    divisors = [(1, 1)]
    for p, e in trial_factors(m, primes):
        if p % 3 != 2:
            continue
        previous = list(divisors)
        power = 1
        for _ in range(e):
            power *= p
            divisors.extend((d * power, 2 * w) for d, w in previous)
    return sum(w * (m // d) for d, w in divisors if d != 1) - 2


def direct_scan(lo, hi, primes, selected):
    prime = prime_table(hi + 8)
    def at_most_two(m):
        if prime[m]:
            return True
        for p in primes:
            if m % p == 0:
                return bool(prime[m // p])
        raise AssertionError('Composite without a small prime factor')
    upper_companion = at_most_two(hi + 8)
    eligible = true = 0
    false_counts = Counter()
    for q in range(hi, lo - 1, -6):
        lower_companion = at_most_two(q + 2)
        if upper_companion and lower_companion:
            eligible += 1
            if prime[q] and prime[q + 6]:
                true += 1
            else:
                left = 0 if prime[q] else direct_defect(q, primes)
                right = 0 if prime[q + 6] else direct_defect(q + 6, primes)
                for d in selected:
                    if left % d == right % d == 0:
                        false_counts[d] += 1
        upper_companion = lower_companion
    return eligible, true, false_counts


def check_window(name):
    lo, hi, expected = WINDOWS[name]
    # The larger table here also handles every gcd to be factored for its divisors.
    sieve_limit = max(MODULUS_LIMIT, isqrt(hi + 8) + 1)
    prime = prime_table(sieve_limit)
    primes = [n for n in range(2, isqrt(hi + 8) + 1) if prime[n]]
    count, eligible, true, histogram = local_scan(lo, hi, primes)
    assert true == expected and sum(histogram.values()) == eligible - true
    factor_limit = isqrt(max(histogram)) + 1
    divisor_primes = [p for p in range(2, factor_limit + 1) if prime[p]]
    hits = Counter()
    for common, multiplicity in histogram.items():
        for d in relevant_divisors(common, divisor_primes):
            hits[d] += multiplicity
    first = next(d for d in range(2, MODULUS_LIMIT + 1) if hits[d] == 0)
    first_prime = next(s for s in range(2, MODULUS_LIMIT + 1) if prime[s] and hits[s] == 0)
    powers = {}
    for p in (2, 3, 5):
        d = p
        while any(common % d == 0 for common in histogram):
            d *= p
        powers[p] = d
    selected = {first, first - 1, first_prime, *powers.values()}
    prior_prime = max(s for s in range(2, first_prime) if prime[s])
    selected.add(prior_prime)
    selected.update(d // p for p, d in powers.items())
    for d in selected:
        if d > MODULUS_LIMIT:
            hits[d] = sum(count for common, count in histogram.items() if common % d == 0)
    check_eligible, check_true, check_counts = direct_scan(lo, hi, primes, selected)
    assert (check_eligible, check_true) == (eligible, true)
    assert all(check_counts[d] == hits[d] for d in selected)
    print(f'{name}: {count} candidate q, {eligible} actual companion pairs, {true} true rights')
    print(f'  first modulus {first}; first prime {first_prime}; first powers {powers}')
    print(f'  independent false counts {[(d, hits[d]) for d in sorted(selected)]}')
    print(f'  distinct nonzero gcds {len(histogram)}; greatest {max(histogram)}')
    return hits


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('window', choices=(*WINDOWS, 'both'), default='both', nargs='?')
    request = parser.parse_args().window
    results = [check_window(key) for key in WINDOWS] if request == 'both' else [check_window(request)]
    if request == 'both':
        combined = results[0] + results[1]
        primes = prime_table(MODULUS_LIMIT)
        first = next(d for d in range(2, MODULUS_LIMIT + 1) if combined[d] == 0)
        first_prime = next(d for d in range(2, MODULUS_LIMIT + 1) if primes[d] and combined[d] == 0)
        print(f'Both windows: first shared exact modulus {first}; first shared exact prime {first_prime}.')
        for name, (lo, hi, expected) in WINDOWS.items():
            trial = [p for p in range(2, isqrt(hi + 8) + 1) if primes[p]]
            _, true, checks = direct_scan(lo, hi, trial, (first, first_prime))
            assert true == expected and not any(checks.values())
