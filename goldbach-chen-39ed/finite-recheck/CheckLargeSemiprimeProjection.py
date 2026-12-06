"""Check the exact two-semiprime parametrization and one original-weight example."""

from math import gcd, isqrt

from CheckHeckeWindowModulus import prime_table, segmented_axis, trial_factors


def prime_list(limit):
    table = prime_table(limit)
    return [p for p in range(2, limit + 1) if table[p]]


def split_and_inert(m, primes):
    factors = trial_factors(m, primes)
    if len(factors) != 2 or any(e != 1 for _, e in factors):
        return None
    split = [p for p, _ in factors if p % 3 == 1]
    inert = [p for p, _ in factors if p % 3 == 2]
    return (split[0], inert[0]) if len(split) == len(inert) == 1 else None


def small_audit(limit, primes):
    semis = passed = 0
    first = None
    for q in range(5, limit + 1, 6):
        low, high = split_and_inert(q, primes), split_and_inert(q + 6, primes)
        if not (low and high):
            continue
        semis += 1
        a, r = low
        b, s = high
        for modulus, _ in trial_factors(gcd(a - 1, b - 1), primes):
            if modulus < 5 or modulus * (modulus - 6) <= q + 6:
                continue
            assert s == r + 6
            h, rem = divmod(b - 1, r)
            assert rem == 0 and h % (6 * modulus) == 0 and a == 1 + h * s
            assert q == h * r * (r + 6) + r
            passed += 1
            if first is None:
                first = (q, modulus, r, s, h)
    return semis, passed, first


def exact_fiber_audit(limit, primes):
    count = (limit - 5) // 6 + 1
    axis_primes = [r for r in primes if r <= isqrt(limit + 6)]
    omega, coefficient = segmented_axis(5, count + 1, axis_primes, True)
    true = false = multiple_inert = 0
    offsets = set()
    for j in range(count):
        q = 5 + 6 * j
        u, v = (coefficient[j] - q) // 2, (coefficient[j+1] - q - 6) // 2
        k = (q + 6) * u - q * v - 6 * u * v
        assert (u-v)*(q+6*u) == 6*u*(u-1) + k
        assert u % 6 == v % 6 == 1
        true_pair = omega[j] == omega[j+1] == 1
        if omega[j] == 1 or omega[j+1] == 1:
            assert (abs(k) < q) == true_pair
        if q > 8 and gcd(q*(q+6), 35) == 1:
            assert (u <= v and k >= -8) == true_pair
            if abs(k) <= 8 and not true_pair:
                assert u - v >= 6 and 6*u*(v-1) >= 6*q-8
        if k:
            assert omega[j] != 1 or omega[j+1] != 1
            if abs(k) <= 10000:
                offsets.add(k)
            continue
        if omega[j] == omega[j+1] == 1:
            assert u == v == 1
            true += 1
        else:
            assert u > v >= 2
            false += 1
            counts = [sum(e for r, e in trial_factors(m, primes) if r % 3 == 2)
                      for m in (q, q + 6)]
            assert (counts[0] == 1) == (counts[1] == 1)
            multiple_inert += counts[0] > 1
    return true, false, multiple_inert, len(offsets)


def multi_inert_fraction_audit(limit, primes):
    count = (limit - 5) // 6 + 1
    axis_primes = [r for r in primes if r <= isqrt(limit + 6)]
    omega, coefficient = segmented_axis(5, count, axis_primes, True)
    fractions = {}
    bodies = 0
    for j in range(count):
        if omega[j] < 3 or omega[j] % 2 == 0:
            continue
        b = 5 + 6*j
        if any(r % 3 == 1 for r, _ in trial_factors(b, primes)):
            continue
        B = (coefficient[j] - b) // 2
        g = gcd(b, B)
        key = (b // g, B // g)
        fractions.setdefault(key, []).append(b)
        bodies += 1
    feasible = []
    for (k, e), left in fractions.items():
        for b in left:
            for t in fractions.get((k + 6*e, e), ()):
                if gcd(b, t) == 1:
                    feasible.append((b, t, k, e))
    return bodies, len(fractions), len(feasible), feasible[:1]


def find_example(primes):
    def factors(m):
        assert isqrt(m) <= primes[-1]
        return trial_factors(m, primes)

    def is_prime(m):
        return factors(m) == [(m, 1)]

    def is_p2(m):
        return sum(e for _, e in factors(m)) <= 2

    for r in (11, 17, 23, 41, 47, 53, 83):
        s = r + 6
        if not is_prime(s):
            continue
        for modulus in primes:
            if not 6 * r * s < modulus < 200000:
                continue
            h = 6 * modulus
            a, b = 1 + h * s, 1 + h * r
            q = r * a
            assert q + 6 == s * b
            if modulus * (modulus - 6) <= q + 6:
                continue
            if gcd((16 - q) * (18 - q), 1050) != 1:
                continue
            if not (is_prime(a) and is_prime(b) and is_p2(q + 2) and is_p2(q + 8)):
                continue
            scale = 7 * q // 6
            assert 5 * scale < 6 * q and 8 * (q + 8) <= 7 * scale
            n0 = 7 * scale // 4
            n = n0 + (16 - n0) % 1050
            while n <= 2 * scale:
                p = n - q
                if is_prime(p) and is_p2(p + 2):
                    assert scale + scale // 2 < n and n % 1050 == 16
                    assert a % 3 == b % 3 == 1 and r % 3 == s % 3 == 2
                    assert (a * (r + 2) - q - 2) % modulus == 0
                    assert (b * (s + 2) - q - 8) % modulus == 0
                    return scale, n, modulus, q, r, s, h, a, b, p, factors(p + 2), factors(q + 2), factors(q + 8)
                n += 1050
    raise ValueError('No example in bounded search')


def find_multi_inert_example():
    k, e = 194021, 15517
    t = k + 6*e
    start = -pow(k, -1, e) % e
    primes = prime_list(15_000_000)
    for body in (k, t):
        coefficient = 1
        for r, exponent in trial_factors(body, primes):
            assert r % 3 == 2
            power = r**exponent
            coefficient *= power + 2*((power-1)//(r-1))
        assert coefficient == body + 2*e
    for j in range(1000):
        h = start + j*e
        a, b = (1 + h*t) // e, (1 + h*k) // e
        q = a*k
        if (a % 6, b % 6) != (1, 1) or gcd((16-q)*(18-q),1050) != 1:
            continue
        if any(r % 3 != 1 for r, _ in trial_factors(a, primes) + trial_factors(b, primes)):
            continue
        assert q + 6 == b*t and isqrt(3*q) <= primes[-1]
        c0, c6 = trial_factors(q+2, primes), trial_factors(q+8, primes)
        if sum(x for _,x in c0) > 2 or sum(x for _,x in c6) > 2:
            continue
        scale = 7*q//6
        n0 = 7*scale//4
        n = n0 + (16-n0) % 1050
        while n <= 2*scale:
            p = n - q
            if trial_factors(p, primes) == [(p, 1)]:
                cp = trial_factors(p+2, primes)
                if sum(x for _,x in cp) <= 2:
                    assert (q+6)*a*e - q*b*e == 6*a*b*e*e
                    assert n % 1050 == 16 and scale+scale//2 < n <= 2*scale
                    assert 5*scale < 6*q and 8*(q+8) <= 7*scale
                    return k, t, e, h, a, b, q, c0, c6, scale, n, p, cp
            n += 1050
    return None


if __name__ == '__main__':
    trial_primes = prime_list(250000)
    print('Through 2,000,000 (double semiprimes, passing large prime moduli, first):',
          small_audit(2_000_000, trial_primes))
    print('All centers through 2,000,000 (true zero, false zero, both multi-inert, distinct small nonzero offsets):',
          exact_fiber_audit(2_000_000, trial_primes))
    print('All coprime multi-inert bodies independently up to 2,000,000 (bodies, fractions, rational gap-six pairs, first):',
          multi_inert_fraction_audit(2_000_000, trial_primes))
    print('Full original companions and true left at hard target:', find_example(trial_primes))
    print('Two multi-inert bodies at one true-weight hard-row target:', find_multi_inert_example())
