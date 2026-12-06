"""Check full divisor regrouping on physical primes and the exponent splitting rule."""

from functools import cache
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
import random


@cache
def factors(n):
    result = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            result.append(p)
            n //= p
        p += 1
    return tuple(result + ([n] if n > 1 else []))


def divisors_with_sign(primes):
    for k in range(len(primes) + 1):
        for selected in combinations(primes, k):
            yield prod(selected), (-1) ** k


def check_genuine_rows():
    rows = exceptions = central = truncated_failures = 0
    pair_rows = correction_rows = 0
    first_failure = None
    for scale in (10**6, 10**7):
        for i in range((scale // 2 - 53) // 1050 + 1, (scale - 53) // 1050 + 1):
            w, p = 11 + 210 * i, 53 + 1050 * i
            if len(factors(p)) != 1:
                continue
            fp = factors(w)
            below = set(q for q in fp if q**3 < scale)
            # Two finite test bands, using exact integer endpoints throughout.
            removed = {q for q in below if 11 <= q <= 19 or (2 * q) ** 3 >= scale}
            kept = below - removed
            raw = list(divisors_with_sign(sorted(below)))
            retained = list(divisors_with_sign(sorted(kept)))
            raw_short = sum(sign for d, sign in raw if d**5 <= scale**2)
            short = sum(sign for d, sign in retained if d**5 <= scale**2)
            long = sum(sign for d, sign in retained if d**5 > scale**2)
            exceptional = int(not kept and bool(removed))
            is_semiprime = int(len(fp) == 2 and min(fp) ** 3 >= scale)
            assert sum(sign for d, sign in raw) == short + long - exceptional
            assert int(len(fp) == 1) == short + long - exceptional - is_semiprime
            terminal = {q for q in below if (2 * q) ** 3 >= scale}
            interior = {q for q in below - terminal if 11 <= q <= 43}
            outside = below - terminal - interior
            marked_count = len(interior)
            exceptional_pair = max(marked_count - 1, 0) if not outside else 0
            exceptional_top = int(not (outside or interior) and bool(terminal))
            fee = marked_count * (marked_count - 1) // 2
            assert 0 <= exceptional_pair <= fee
            weights = []
            for d, sign in divisors_with_sign(sorted(outside | interior)):
                if sum(d % q == 0 for q in interior) <= 1:
                    weights.append((d, sign))
            a = sum(sign for d, sign in weights if d**5 <= scale**2)
            h = sum(sign for d, sign in weights if d**5 > scale**2)
            assert int(len(fp) == 1) == a + h + exceptional_pair - exceptional_top - is_semiprime
            pair_rows += marked_count >= 2
            correction_rows += exceptional_pair > 0
            if raw_short != short - exceptional:
                truncated_failures += 1
                if first_failure is None:
                    first_failure = (scale, w, p, raw_short, short, exceptional)
            rows += 1
            central += is_semiprime
            exceptions += exceptional
    assert central and exceptions and truncated_failures and correction_rows
    return rows, central, exceptions, truncated_failures, first_failure, pair_rows, correction_rows


def check_factor_windows():
    unit = 300000
    nu = 30
    b = 2 * unit // 5 + nu
    cap, gap_end = unit - 2 * b - 4 * nu, 3 * b - unit + 5 * nu
    max_prime = unit // 3 - nu
    long_scales = set(range(unit // 2, 2 * unit // 3 + 1, 517))
    long_scales.update((unit // 2 - 1, 2 * unit // 3 + 1))
    switch = unit - b - 2 * nu
    long_scales.update((switch - 1, switch, switch + 1))
    rng = random.Random(39)
    lists = [[], [cap, cap], [max_prime, b - max_prime], [gap_end + 1, b - gap_end - 1]]
    for _ in range(3500):
        total = rng.randrange(1, b + 1)
        cuts = sorted({0, total, *(rng.randrange(total + 1) for _ in range(rng.randrange(7)))})
        tags = [j - i for i, j in zip(cuts, cuts[1:])]
        if all(x <= cap or gap_end < x <= max_prime for x in tags):
            rng.shuffle(tags)
            lists.append(tags)
    checks = 0
    for tags in lists:
        t = sum(tags)
        largest = max(tags, default=0)
        assert t <= b and all(x <= cap or gap_end < x <= max_prime for x in tags)
        for m in long_scales:
            if largest <= cap:
                threshold = 2 * t - m + 2 * nu
                r = 0
                for x in tags:
                    if r >= threshold:
                        break
                    r += x
            else:
                r = t if m <= switch else largest
            assert r <= unit - m - nu // 2 and 2 * t - r <= m - nu // 2
            checks += 1
    return checks


def check_euler_removal():
    interior = {11, 13}
    terminal = {31}
    bad = interior | terminal
    for n in range(1, 2201):
        ps = factors(n)
        phi = n // prod(set(ps)) * prod(p - 1 for p in set(ps))
        actual = Fraction((-1) ** len(ps), phi) if len(set(ps)) == len(ps) and not bad.intersection(ps) else 0
        total = Fraction(0)
        marked_total = Fraction(0)
        keep_one = len(set(ps)) == len(ps) and not terminal.intersection(ps) and len(interior.intersection(ps)) <= 1
        marked_actual = Fraction((-1) ** len(ps), phi) if keep_one else 0
        for d, sign in divisors_with_sign(sorted(set(ps))):
            quotient_primes = factors(n // d)
            if all(p in bad for p in quotient_primes):
                denominator = prod(p - 1 for p in factors(d)) * prod(p - 1 for p in quotient_primes)
                summand = Fraction(sign, denominator)
                total += summand
                marked_total += (1 - len(interior.intersection(quotient_primes))) * summand
        assert actual == total
        assert marked_actual == marked_total
    return 2200


def check_one_mark_windows():
    unit = 3_000_000_000
    s = unit // 10000
    top_gap = s * s // unit
    b = 2 * unit // 5 + s
    u, v = unit - 2*b - 4*s, 3*b - unit + 5*s
    maximum = unit // 3 - top_gap
    switch = unit - b - 2*s
    scales = set(range(unit // 2, 2*unit // 3 + 1, unit // 719))
    scales.update((unit // 2 - 1, 2*unit // 3 + 1, switch - 1, switch, switch + 1))
    examples = [[], [u, u], [maximum, b-maximum], [v+1, b-v-1], [u+1], [v],
                [u+1, u//2, b-(u+1)-u//2], [v, u//2, b-v-u//2]]
    rng = random.Random(198)
    for _ in range(2400):
        t = rng.randint(1, b)
        if rng.randrange(2) and t > v:
            first = rng.randint(u+1, v)
        else:
            first = 0
        cuts = sorted({0, t-first, *(rng.randrange(t-first+1) for _ in range(rng.randrange(8)))})
        parts = ([first] if first else []) + [y-x for x, y in zip(cuts, cuts[1:])]
        if max(parts) <= maximum and sum(u < x <= v for x in parts) <= 1:
            rng.shuffle(parts)
            examples.append(parts)
    count = 0
    for parts in examples:
        t = sum(parts)
        largest = max(parts, default=0)
        assert t <= b and largest <= maximum and sum(u < x <= v for x in parts) <= 1
        for m in scales:
            if largest > v:
                r = t if m <= switch else largest
            else:
                r = 0
                for x in sorted(parts, reverse=True):
                    if r >= 2*t-m+2*s:
                        break
                    r += x
            assert r <= unit-m-top_gap//3 and 2*t-r <= m-top_gap//3
            count += 1
    return count


if __name__ == "__main__":
    rows, central, exceptions, failures, first, pair_rows, corrected = check_genuine_rows()
    print(f"{rows} genuine prime rows; {central} true central semiprimes; {exceptions} sieve changes")
    print(f"{failures} failures if the same identity is imposed on the short range alone; first {first}")
    print(f"{check_factor_windows()} exponent windows; {check_euler_removal()} exact Euler coefficients")
    print(f"{pair_rows} genuine rows with two marked factors; {corrected} nonzero pair corrections")
    print(f"{check_one_mark_windows()} exponent windows with one marked factor allowed")
