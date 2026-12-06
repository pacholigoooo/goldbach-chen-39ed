"""Count all compatible target classes on a four-prime wheel for a genuine hard-row stock."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, log, prod
from pathlib import Path
import sys

from CheckChen39FiniteCenteredCoverage import prime_and_p2_tables, trial_factors

sys.path.insert(0, str(Path(__file__).resolve().parent / "astra-central"))
from CheckChen39ActualSmallPrimeSupply import LOCAL, PERIOD, WHEEL, crt_projection, primes_through, wheel_prime_flags


RIGHT_CLASS = 647
TARGET_CLASS = 16


def prime_or_semiprime(n, primes):
    for p in primes:
        if p**3 > n:
            return True
        if n % p == 0:
            quotient = n // p
            for r in primes:
                if r * r > quotient:
                    return True
                if quotient % r == 0:
                    return False
            raise ArithmeticError("Incomplete prime table for quotient")
    raise ArithmeticError("Incomplete prime table for cube-root test")


def physical_stock(x):
    lo, hi = 5 * x // 6, 7 * x // 8
    first = lo + 1 + (RIGHT_CLASS - lo - 1) % WHEEL
    count = (hi - first) // WHEEL + 1
    primes = primes_through(isqrt(hi + 8))
    assert first < hi and (first + 8) // 5 > primes[-1]
    for t in (first, first + 2, first + 6, (first + 8) // 5):
        assert gcd(t, WHEEL) == 1
    assert (first + 8) % 5 == 0
    sieve_primes = [p for p in primes if WHEEL % p]
    # At p > 7, a factor of (q+8)/5 is exactly a factor of q+8.
    q_flags, twin_flags, quotient_flags = (wheel_prime_flags(first, count, shift, sieve_primes)
                                            for shift in (0, 6, 8))
    rights = []
    for i, flag in enumerate(q_flags):
        if flag and twin_flags[i] and quotient_flags[i]:
            q = first + i * WHEEL
            if prime_or_semiprime(q + 2, primes):
                rights.append(q)
    return rights


def local_numerators():
    rows = []
    for p in LOCAL:
        exclusions = {t % p for t in (0, -2, -6, -8)}
        rows.append([p-4-len({b, (b+2) % p} - exclusions) for b in range(p)])
    return [prod(row[b % p] for row, p in zip(rows, LOCAL)) for b in range(PERIOD)]


def check_scale(x, numerators):
    rights = physical_stock(x)
    counts = crt_projection([(q,) for q in rights], 0)
    expected_mean = prod(p-2 for p in LOCAL)
    assert sum(counts) == len(rights) * expected_mean
    denominator = prod(p-4 for p in LOCAL)
    assert sum(numerators) == denominator * expected_mean
    # Compare the rational numbers before scaling by the real factor log(X)^4/X.
    worst = 0
    for b, count in enumerate(counts):
        if count * numerators[worst] < counts[worst] * numerators[b]:
            worst = b
    normalized = Fraction(counts[worst] * denominator, numerators[worst])
    assert normalized <= len(rights)
    if x == 10**8:
        lo, hi = 5*x//6, 7*x//8
        trial_stock = [q for q in range(lo + 1 + (RIGHT_CLASS-lo-1) % WHEEL, hi+1, WHEEL)
                       if all(len(trial_factors(t)) == 1 for t in (q, q+6, (q+8)//5))
                       and len(trial_factors(q+2)) <= 2]
        assert trial_stock == rights
        # Literal enumeration, independent of the successive CRT projections.
        direct = [sum(gcd((b-q)*(b+2-q), PERIOD) == 1 for q in rights) for b in range(PERIOD)]
        assert direct == counts
    else:
        for b in {0, 1, PERIOD-1, worst, counts.index(min(counts))}:
            assert counts[b] == sum(gcd((b-q)*(b+2-q), PERIOD) == 1 for q in rights)
    clean = sum(gcd(q+2, PERIOD) == 1 for q in rights)
    assert counts[PERIOD-2] == clean and normalized <= clean
    return (x, len(rights), clean, min(counts), max(counts), worst, counts[worst],
            str(normalized), f"{float(normalized) * log(x)**4/x:.8g}")


def check_two_branch_vertices():
    limit = 262_144
    primes, p2 = prime_and_p2_tables(limit+8)
    branches = {}
    tags = {}
    for kind, (residue, shift) in {"A": (17, 2), "B": (23, 8)}.items():
        first = max(LOCAL)**2 + 1
        first += (residue-first) % 30
        rights = [q for q in range(first, limit+1, 30)
                  if primes[q] and primes[q+6] and p2[q+2] and p2[q+8]]
        branch_tags = Counter(gcd(q+shift, PERIOD) for q in rights)
        assert set(branch_tags) <= {1, *LOCAL}
        branches[kind], tags[kind] = rights, branch_tags
    # Integer weight 3 makes the support minima exact integers in this check.
    weight = 3
    floor = weight*tags["A"][1] + tags["B"][1]
    floor += sum(min(weight*tags["A"][p], tags["B"][p]) for p in LOCAL)
    observed = []
    for bs in product((-2, -8), repeat=len(LOCAL)):
        modular_lifts = (r*(PERIOD//p)*pow(PERIOD//p, -1, p) for p, r in zip(LOCAL, bs))
        b = sum(modular_lifts) % PERIOD
        for_center = {k: sum(gcd(b-q, PERIOD)==1 for q in rights) for k,rights in branches.items()}
        for_both = {k: sum(gcd((b-q)*(b+2-q), PERIOD)==1 for q in rights) for k,rights in branches.items()}
        assert for_center == for_both
        count = weight*for_both["A"] + for_both["B"]
        predicted = floor + sum(abs(weight*tags["A"][p]-tags["B"][p])
                                for p, r in zip(LOCAL, bs)
                                if (r == -2) != (weight*tags["A"][p] >= tags["B"][p]))
        assert count == predicted
        observed.append(count)
    assert min(observed) == floor
    return {k: (len(branches[k]), dict(sorted(tags[k].items()))) for k in branches}, min(observed), max(observed)


if __name__ == "__main__":
    assert WHEEL == 1050 and LOCAL == (11, 13, 17, 19) and PERIOD == 46_189
    assert gcd((TARGET_CLASS-RIGHT_CLASS)*(TARGET_CLASS-RIGHT_CLASS+2), WHEEL) == 1
    numerator = local_numerators()
    print("Two-branch exact minima, all 16 target vertices:", check_two_branch_vertices())
    print("X, right endpoints, clean q+2, min and max compatible counts, worst b, its count, min M_b/P, scaled minimum")
    for scale in (10**8, 10**9, 10**10, 10**11):
        print(*check_scale(scale, numerator), flush=True)
