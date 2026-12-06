"""Check residue label collisions, two-stage counting, and genuine hard-row witnesses."""

from fractions import Fraction
from itertools import permutations, product
from math import factorial, prod

from CheckChen39FiniteCenteredCoverage import prime_and_p2_tables


def inclusion_exclusion(labels, sizes, codes):
    total = 0
    for bits in range(1 << len(labels)):
        subset = [label for i, label in enumerate(labels) if bits & (1 << i)]
        choices = prod(size - len({code[label] for label in subset})
                       for size, code in zip(sizes, codes))
        total += (-1) ** len(subset) * choices
    return total


def direct_count(labels, sizes, codes):
    return sum(all(any(code[label] == value for code, value in zip(codes, row))
                   for label in labels) for row in product(*(range(size) for size in sizes)))


def verify_all_three_label_maps():
    labels = tuple(range(3))
    maps = list(product(labels, repeat=3))
    least, largest, equality = 27, 0, 0
    for codes in product(maps, repeat=3):
        count = inclusion_exclusion(labels, (3, 3, 3), codes)
        least, largest = min(least, count), max(largest, count)
        equality += count == factorial(3)
    assert least == factorial(3)
    for codes in ((maps[0], maps[0], maps[0]), (maps[5], maps[12], maps[20]),
                  (labels, tuple(reversed(labels)), labels)):
        assert direct_count(labels, (3, 3, 3), codes) == inclusion_exclusion(labels, (3, 3, 3), codes)
    return len(maps)**3, least, largest, equality


def live_after_first_stage(q, branch, primes, row):
    if any(q % p == a for p, a in zip(primes, row)):
        return False
    companion = sum((q - 2) % p == a for p, a in zip(primes, row))
    return companion <= (1 if branch == "A" else 0)


def verify_two_stages():
    first, last = (7, 11), (13, 17, 19)
    rights = {17: "A", 563: "B"}
    first_space, last_space = prod(first), prod(last)
    weighted_survivors = blocked_total = factorial_floor = exact_first_m = 0
    counts_by_size = [0] * (len(rights) + 1)
    for row in product(*(range(p) for p in first)):
        survivors = [q for q, branch in rights.items() if live_after_first_stage(q, branch, first, row)]
        m = len(survivors)
        counts_by_size[m] += 1
        weighted_survivors += m
        maps = [{q: q % p for q in survivors} for p in last]
        blocked_total += inclusion_exclusion(survivors, last, maps)
        prefix = inclusion_exclusion(survivors, last[:m], maps[:m])
        assert prefix >= factorial(m)
        exact_first_m += prefix * prod(last[m:])
        factorial_floor += factorial(m) * prod(last[m:])
    v = prod(Fraction(p - 2, p) for p in first)
    s = sum(Fraction(1, p - 2) for p in first)
    assert Fraction(weighted_survivors, first_space) == v * (2 + s)
    assert Fraction(weighted_survivors, first_space) <= Fraction(len(last), 2)
    assert blocked_total >= exact_first_m >= factorial_floor
    assert Fraction(blocked_total, first_space * last_space) >= Fraction(factorial(len(last)), max(last)**len(last))
    return counts_by_size, first_space * last_space, blocked_total, exact_first_m, factorial_floor


def verify_affine_threshold():
    first, last = (7, 11), (13, 17, 19)
    rights = {17: "A", 47: "A", 23: "B", 563: "B"}
    k, y = len(last), max(last)
    by_size = [0] * (len(rights)+1)
    blocked = 0
    for row in product(*(range(p) for p in first)):
        survivors = [q for q, branch in rights.items() if live_after_first_stage(q, branch, first, row)]
        m = len(survivors)
        by_size[m] += 1
        codes = [{q: q % p for q in survivors} for p in last]
        actual = inclusion_exclusion(survivors, last, codes)
        blocked += actual
        if m <= k:
            # In the collision-free model, count exactly one hit per label.
            exact_once = sum(prod(p-m for p in last if p not in assigned)
                             for assigned in permutations(last, m))
            assert actual >= exact_once
            assert Fraction(actual, prod(last)) >= Fraction(factorial(m), y**m)
    mean = Fraction(sum(m*c for m, c in enumerate(by_size)), prod(first))
    assert Fraction(k,2) < mean <= k and by_size[k+1] > 0
    assert Fraction(blocked, prod(first)*prod(last)) >= Fraction(factorial(k), y**k)
    return by_size, str(mean), blocked


def verify_physical_window():
    scale = 131_072
    first, last = (7,), (11, 13)
    modulus = 30 * prod(first + last)
    prime, p2 = prime_and_p2_tables(2 * scale + 8)

    def chen(t):
        return t >= 2 and prime[t] and p2[t + 2]

    stock = {17: "A", 563: "B"}
    assert all(chen(q) and chen(q + 6) for q in stock)
    actual_rights = [q for q in range(2, 2 * scale + 1) if chen(q) and chen(q + 6)]
    bad, partial = set(), set()
    for a in range(16, modulus, 30):
        survivors = [q for q, kind in stock.items()
                     if live_after_first_stage(q, kind, first, [a % p for p in first])]
        if all(any(q % p == a % p for p in last) for q in survivors):
            bad.add(a)
        if all(not live_after_first_stage(q, kind, first + last,
                                         [a % p for p in first + last]) for q, kind in stock.items()):
            partial.add(a)
    assert bad.issubset(partial)
    targets = integral_bad = stock_bad_hits = full_bad_hits = real_witnesses = 0
    branch_histogram = {}
    for n in range(scale + scale // 2 + 1, 2 * scale + 1):
        if n % 30 != 16:
            continue
        targets += 1
        in_bad = n % modulus in bad
        integral_bad += in_bad
        stock_hit = any(chen(n-q) for q in stock)
        stock_bad_hits += in_bad and stock_hit
        any_hit = False
        for q in actual_rights:
            if q >= n:
                break
            p = n - q
            if not chen(p):
                continue
            real_witnesses += 1
            any_hit = True
            if p in (3, 5):
                case = "small left"
            elif q == 5:
                case = "fixed right"
            else:
                assert q % 30 in (17, 23)
                kind = "A" if q % 30 == 17 else "B"
                assert prime[(q + (8 if kind == "A" else 2)) // 5]
                if p > max(first + last)**2:
                    assert live_after_first_stage(q, kind, first + last, [n % t for t in first + last])
                case = kind
            branch_histogram[case] = 1 + branch_histogram.get(case, 0)
        full_bad_hits += in_bad and any_hit
    assert stock_bad_hits == 0 and full_bad_hits == integral_bad and integral_bad > 0
    return (modulus, len(bad), len(partial), targets, integral_bad, stock_bad_hits, full_bad_hits,
            len(actual_rights), real_witnesses, branch_histogram)


def verify_omitted_prime(limit=100_000_000):
    """Two hard branches in one 7-class, spread over all clean 13-by-17 classes."""
    from collections import Counter
    from math import isqrt

    upper = limit + 8
    composite = bytearray(upper // 2 + 1)
    composite[0] = 1
    for p in range(3, isqrt(upper) + 1, 2):
        if not composite[p // 2]:
            start = p * p // 2
            composite[start::p] = bytes([1]) * ((len(composite) - 1 - start) // p + 1)
    def odd_prime(n):
        return n > 1 and n % 2 == 1 and not composite[n // 2]

    small = [p for p in range(3, isqrt(upper) + 1, 2) if odd_prime(p)]
    def p2(n):
        if odd_prime(n):
            return True
        for p in small:
            if p*p > n:
                break
            if n % p == 0:
                return odd_prime(n // p)
        return False

    clean = {p: {b for b in range(p) if all((b+t) % p for t in (0, 2, 6, 8))}
             for p in (13, 17)}
    all_pairs = set(product(clean[13], clean[17]))
    assert len(all_pairs) == 117
    result = {}
    for kind, start30, forced, free in (("A", 17, 8, 2), ("B", 23, 2, 8)):
        start = next(q for q in range(1_000_001, 1_000_211) if q % 30 == start30 and q % 7 == 2)
        counts = Counter()
        for q in range(start, limit + 1, 210):
            key = (q % 13, q % 17)
            if key not in all_pairs or not odd_prime(q) or not odd_prime(q+6):
                continue
            if odd_prime((q+forced) // 5) and p2(q+free):
                counts[key] += 1
        assert counts.keys() == all_pairs
        result[kind] = (sum(counts.values()), min(counts.values()), max(counts.values()))
    if limit == 100_000_000:
        assert result == {"A": (3658, 18, 45), "B": (3502, 18, 50)}
    return result


def verify_external_single_tag():
    primes, p2 = prime_and_p2_tables(1300)
    y, q = 26, 17
    cases = [(97, 1259, 13), (1021, 1019, 1)]
    for external, p, quotient in cases:
        n = p+q
        assert all(primes[v] for v in (p, q, q+6, external))
        assert all(p2[v] for v in (p+2, q+2, q+8))
        assert n % 30 == 16 and (q-n-2) % external == 0 and p > y*y
        assert (p+2) == external*quotient
        assert quotient==1 or (primes[quotient] and 11 < quotient <= y//2)
    return cases


if __name__ == "__main__":
    print("Genuine external-tag exceptions:", verify_external_single_tag())
    print("All three-label maps:", verify_all_three_label_maps())
    print("Two stages: survivor histogram, all rows, covered rows, first-m rows, factorial lower count:",
          verify_two_stages())
    print("Mean above k/2, including rows with m>k:", verify_affine_threshold())
    print("Original hard window and independently counted witnesses:", verify_physical_window())

    print("Genuine classes above one million, obstructed at 7:", verify_omitted_prime())
