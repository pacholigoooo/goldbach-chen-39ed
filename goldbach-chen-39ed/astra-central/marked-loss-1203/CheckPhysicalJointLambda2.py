"""Exact constants and physical divisor identities for PhysicalJointLambda2.md."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb, factorial, gcd, isqrt, prod


def positive_log_bounds(x, terms=40):
    """Positive atanh series with an outward geometric tail."""
    t = (x - 1) / (x + 1)
    assert 0 <= t < 1
    power = t
    lower = F(0)
    for k in range(terms):
        lower += 2 * power / (2 * k + 1)
        power *= t * t
    return lower, lower + 2 * power / ((2 * terms + 1) * (1 - t * t))


def test_bounds():
    log2_low, log2_high = positive_log_bounds(F(2))
    lam = 8 * log2_high - 5
    assert 8 * log2_low > 5
    lower, upper = F(19, 1000), F(445, 100)
    assert 2 * F(480694402140, 10**14) / F(4999, 10000) > lower
    assert F(2) / F(45, 100) < upper
    loss = upper * lam**5 / factorial(5)
    short = lower * (4 - lam) - loss
    no_tag_error = (2 * upper) * (2 * log2_high)**18 / factorial(18)
    shell = lower * (3 - lam) - loss - 4 * no_tag_error
    assert loss < F(1786, 10**6)
    assert no_tag_error < F(1, 10**8)
    assert short > F(638, 10000) and shell > F(448, 10000)
    assert lower - 4 * no_tag_error > F(189, 10000)
    b = F(27, 25)
    logb_low, _ = positive_log_bounds(b)
    five = lower * logb_low**5 / (factorial(2) * factorial(3) * b**2)
    negative_short = 5 * (2 - b)**2 - 4
    assert negative_short == F(29, 125)
    assert five > F(36, 10**10)
    assert 2 * five * negative_short > F(16, 10**10)
    c = F(45, 10000)
    cutoff = 19 * c / 18
    rank21 = cutoff**2 - 19 * (cutoff - c)**2
    assert rank21 == F(21375, 10**9)
    sigma = F(1, 100000)
    assert 2 * sigma < c
    lower_rank_width = max(comb(k, k//2) for k in range(2, 20, 2))
    rank20_width = 2 * comb(19, 8)
    assert rank20_width == 151164 and lower_rank_width == 48620
    retained = rank21 - max(rank20_width, lower_rank_width) * sigma**2
    assert retained == F(62586, 10**10)
    assert F(638, 10000) - F(63, 1000) - upper/10000 > F(35, 100000)
    assert F(15, 8) / F(65, 64) == F(24, 13) > F(4, 3)**2
    assert F(4, 3) / (1 + F(4, 3*8)) == F(8, 7)
    assert 8**4 == 4096 and F(8**3, 7) > 4
    scale = 10**12
    for name, value, lower_bound in [
        ("short", short, True), ("shell", shell, True), ("negative cost", loss, False),
        ("five-tag mass", five, True), ("absolute excess", 2 * five * negative_short, True),
    ]:
        num = (value * scale).numerator
        den = (value * scale).denominator
        outward = num // den if lower_bound else -(-num // den)
        print(f"{name}: {'>' if lower_bound else '<'} {outward} / {scale}")
    print("original-rank-21 pointwise bound:", rank21)
    print("retained after the fixed central cut:", retained)


def primes_up_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p) // p + 1)
    return [p for p in range(2, n + 1) if sieve[p]]


def factors(n, small_primes):
    answer = []
    for p in small_primes:
        if p*p > n:
            break
        while n % p == 0:
            answer.append(p)
            n //= p
    if n > 1:
        answer.append(n)
    return answer


def add_square(poly, linear, sign):
    """Accumulate sign times a square in independent symbols log(prime)."""
    terms = [(v, c) for v, c in sorted(linear.items()) if c]
    for (v, c), (w, e) in combinations_with_replacement(terms, 2):
        poly[v, w] += sign * c * e * (1 if v == w else 2)


def add_product(poly, left, right, factor):
    for v, c in left.items():
        for w, e in right.items():
            poly[tuple(sorted((v, w)))] += factor * c * e


def reduced(poly):
    return {key: value for key, value in poly.items() if value}


def test_identity(q, qf, tf):
    t = q + 6
    primes = qf + tf
    assert len(primes) == len(set(primes))
    assert min(primes) > 7 and (q + 2)**2 < q*t < (q + 3)**2
    complete, small, singletons, folded = (defaultdict(int) for _ in range(4))
    middle, central, short1 = (defaultdict(int) for _ in range(3))
    mixed = defaultdict(int)
    q_mask = (1 << len(qf)) - 1
    short0 = 0
    cut = 3 * (q + 2) // 4
    for mask in range(1 << len(primes)):
        chosen = [r for k, r in enumerate(primes) if mask >> k & 1]
        d = prod(chosen)
        mu = (-1)**len(chosen)
        # Q = 49.  The choice y=7 is for this finite identity test.
        delta = {r: -1 for r in chosen}
        delta[7] = 2
        add_square(complete, delta, mu)
        if d <= 49:
            add_square(small, delta, mu)
            short0 += mu
            for r, coeff in delta.items():
                short1[r] += mu * coeff
        if len(chosen) == 0 or (len(chosen) == 1 and chosen[0] <= 49):
            add_square(singletons, delta, mu)
        if d <= q + 2:
            linear = {r: (1 if r not in chosen else -1) for r in primes}
            add_square(folded, linear, mu)
            if mask & q_mask and mask & ~q_mask:
                add_square(mixed, linear, mu)
            if 49 < d <= cut:
                add_square(middle, linear, mu)
            if cut < d:
                add_square(central, linear, mu)
    expected = {(q,t): 2} if len(qf) == len(tf) == 1 else {}
    assert reduced(complete) == expected
    assert reduced(small) == reduced(singletons)
    multiplier = 1 + (-1)**len(primes)
    assert reduced({key: multiplier * val for key, val in folded.items()}) == {
        key: 4 * val for key, val in expected.items()
    }
    # Compare four times (12), including the deleted central band, coefficient by coefficient.
    shift = {r: 1 for r in primes}
    shift[7] = -4
    recovered = defaultdict(int)
    for key, val in small.items():
        recovered[key] += 4 * (multiplier - 1) * val
    for part in (middle, central):
        for key, val in part.items():
            recovered[key] += multiplier * val
    add_square(recovered, shift, multiplier * short0)
    add_product(recovered, shift, short1, 4 * multiplier)
    tail = {key: 4 * (complete[key] - small[key]) for key in complete.keys() | small.keys()}
    assert reduced(recovered) == reduced(tail)
    # Physical pure-divisor polynomial: four times (18).
    q_log = dict.fromkeys(qf, 1)
    t_log = dict.fromkeys(tf, 1)
    log_difference = {**dict.fromkeys(qf, -1), **t_log}
    mangoldt_difference = {}
    if len(qf) == 1:
        mangoldt_difference[q] = 1
    if len(tf) == 1:
        mangoldt_difference[t] = -1
    pure_formula = defaultdict(int)
    for fs in [qf, tf]:
        if len(fs) == 1:
            pure_formula[fs[0], fs[0]] += 4
        elif len(fs) == 2:
            pure_formula[tuple(fs)] += 8
    add_square(pure_formula, q_log | t_log, -1)
    add_product(pure_formula, log_difference, mangoldt_difference, 4)
    add_square(pure_formula, log_difference, -(-1)**len(tf))
    assert reduced(pure_formula) == reduced(
        {key: folded[key] - mixed[key] for key in folded.keys() | mixed.keys()}
    )
    # Check the nonnegative mixed layer via sums of squares or log(q)*log(t).
    positive = defaultdict(int)
    if min(len(qf), len(tf)) >= 2 and multiplier:
        if len(qf) % 2:
            add_product(positive, q_log, t_log, 4)
        else:
            for fs in (qf, tf):
                linear = {fs[0]: -1, fs[1]: 1} if len(fs) == 2 else dict.fromkeys(fs, 1)
                add_square(positive, linear, 2)
    if multiplier or min(len(qf), len(tf)) == 1:
        assert reduced(mixed) == reduced(positive)
    # Test the two-short-prime formula at the exact cut, and at a smaller cut.
    floor_root = isqrt(isqrt(q**3))
    ceil_root = floor_root + (floor_root**4 < q**3)
    exact_cut = q - ceil_root
    assert q >= 4096
    for cutoff in (exact_cut, isqrt(q*t)//2):
        labels = sum(r*s <= cutoff for r in qf if r*r < q for s in tf if s*s < t)
        twice_bracket = -(-1)**len(qf) - (-1)**len(tf) + 2 * labels
        if max(len(qf), len(tf)) > 2:
            continue  # One of the physical J factors is exactly zero.
        if min(len(qf), len(tf)) == 2 and qf[0]*tf[0] > cutoff:
            assert cutoff != exact_cut and twice_bracket == -2
        else:
            assert twice_bracket == 2 * bool(expected)
    return bool(expected)


def test_wheels():
    rows = 0
    for n in range(4, 1050, 6):
        if n % 30 in (4, 16, 28):
            u = 131 if n % 7 in (2, 4) else 71
            q, v = 5*u - 8, 5*u - 6
        else:
            u = 131 if n % 7 in (1, 3) else 71
            q, v = 5*u - 2, 5*u + 6
        assert gcd(u * v * q * (q + 6), 210) == 1
        assert gcd((n - q) * (n - q + 2), 210) == 1
        assert {q + 2, q + 8} == {5*u, v}
        rows += 1
    assert rows == 175
    print("physical target residue classes:", rows)


def test_physical_rows():
    x = 10**7
    bottom, top = 5*x//6, 7*x//8
    small_primes = primes_up_to(isqrt(2*x + 20))
    for arm, n_residue, q_residue in [("A", 16, 647), ("B", 10, 653)]:
        n = 33*x//20
        n += (n_residue - n) % 1050
        assert x + x//2 < n <= 2*x and n % 6 == 4
        first = bottom + 1 + (q_residue - bottom - 1) % 1050
        count = pairs = positive_mixed = 0
        first_mixed = None
        for q in range(first, top - 5, 1050):
            t = q + 6
            u, v = ((q + 8)//5, q + 2) if arm == "A" else ((q + 2)//5, q + 8)
            if not (bottom < 5*u - 8 and 5*u - 2 <= top):
                continue
            p = n - q
            uf, vf = factors(u, small_primes), factors(v, small_primes)
            if len(uf) != 1 or len(vf) > 2 or min(vf)**20 <= x**3:
                continue
            if len(factors(p, small_primes)) != 1 or len(factors(p + 2, small_primes)) > 2:
                continue
            qf, tf = factors(q, small_primes), factors(t, small_primes)
            right = qf + tf + uf + vf + [5]
            if len(right) != len(set(right)):
                continue
            assert gcd(q, t) == 1
            pairs += test_identity(q, qf, tf)
            if min(len(qf), len(tf)) >= 2 and (len(qf) + len(tf)) % 2 == 0:
                positive_mixed += 1
                if first_mixed is None:
                    first_mixed = (q, qf, tf, p, u, vf)
            count += 1
        assert count > 0
        print(f"{arm}: X={x}, n={n}, actual checks={count}, double primes={pairs}, "
              f"positive mixed={positive_mixed}")
        if first_mixed:
            print("first positive mixed (q, factors(q), factors(t), p, u, factors(v)):", first_mixed)


if __name__ == "__main__":
    test_bounds()
    test_wheels()
    test_physical_rows()
