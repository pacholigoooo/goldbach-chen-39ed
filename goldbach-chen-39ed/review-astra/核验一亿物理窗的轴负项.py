"""核验一亿尺度两轴的截断费用，并在整数上核对模 3 半和系数。"""

from collections import Counter
from itertools import combinations
from math import isqrt, prod


X = 100_000_000
LOW = 5 * X // 6
HIGH = 7 * X // 8
CUT = 8317
WHEEL = (353, 653)


def primes_through(limit):
    is_prime = [True] * (limit + 1)
    for prime in range(2, isqrt(limit) + 1):
        if is_prime[prime]:
            for multiple in range(prime * prime, limit + 1, prime):
                is_prime[multiple] = False
    return [value for value in range(2, limit + 1) if is_prime[value]]


def factor(value, primes):
    factors = []
    for prime in primes:
        if prime * prime > value:
            break
        while value % prime == 0:
            factors.append(prime)
            value //= prime
    if value > 1:
        factors.append(value)
    return tuple(factors)


def negatives(center, factors):
    result = []
    for size in range(1, len(factors) + 1, 2):
        for group in combinations(factors, size):
            divisor = prod(group)
            if CUT < divisor and divisor * divisor < center:
                result.append(divisor)
    return result


def five_factor_products(primes, chosen=(), value=1, start=0):
    remaining = 5 - len(chosen)
    if remaining == 0:
        if LOW < value <= HIGH:
            yield value, chosen
        return
    for index in range(start, len(primes)):
        prime = primes[index]
        if value * prime**remaining > HIGH:
            break
        yield from five_factor_products(primes, chosen + (prime,), value * prime, index + 1)


def wheel_centers(residue):
    first = LOW + 1 + (residue - LOW - 1) % 1050
    return range(first, HIGH + 1, 1050)


def check_balanced_centers(primes):
    possible = {}
    for residue in WHEEL:
        for w in wheel_centers(residue):
            divisors = factor(w, primes)
            if len(divisors) != 2 or divisors[0] == divisors[1] or divisors[0] <= CUT:
                continue
            if len(factor((w + 2) // 5, primes)) != 1:
                continue
            for branch, b in (("A", w - 6), ("B", w + 6)):
                if len(factor(b, primes)) == 1 and len(factor(b + 2, primes)) <= 2:
                    possible.setdefault((branch, residue), []).append(w)
    assert possible == {
        ("A", 353): [84_914_903, 85_913_453],
        ("B", 353): [84_166_253, 84_914_903],
        ("B", 653): [84_504_653, 85_808_753],
    }
    return possible


def half_log_coefficients(factors):
    """Return the coefficient of each log(p) in log(m) H_chi(m)."""
    center = prod(factors)
    coefficients = dict.fromkeys(factors, 0)
    for size in range(len(factors) + 1):
        for group in combinations(factors, size):
            if prod(group) ** 2 >= center:
                continue
            sign = (-1) ** sum(p % 3 == 2 for p in group)
            for p in factors:
                coefficients[p] += sign * (1 - 2 * (p in group))
    return coefficients


def check_mod_three(primes):
    checked = 0
    for center in range(2, 10_001, 3):
        factors = factor(center, primes)
        if len(set(factors)) != len(factors):
            continue
        split = [p for p in factors if p % 3 == 1]
        inert = [p for p in factors if p % 3 == 2]
        expected = dict.fromkeys(factors, 0)
        if len(inert) == 1:
            expected[inert[0]] = 2 ** len(split)
        assert half_log_coefficients(factors) == expected
        outer = dict.fromkeys(factors, 0)
        for size in range(len(split) + 1):
            for removed in combinations(split, size):
                remaining = [p for p in factors if p not in removed]
                for p, coefficient in half_log_coefficients(remaining).items():
                    outer[p] += (-2) ** size * coefficient
        assert all(value == int(len(factors) == 1) for value in outer.values())
        checked += 1
    assert checked == 2282
    return checked


def check_counterexamples(primes):
    for target, right, even_center in (
        (150_000_154, 83_333_597, "u"),
        (150_000_178, 84_914_897, "w"),
    ):
        left = target - right
        u, w = (right + 8) // 5, right + 6
        assert right % 1050 == 347 and target % 30 in (4, 16, 28)
        assert target % 7 not in (2, 4) and LOW < right < w <= HIGH
        decompositions = [factor(v, primes) for v in (left, left + 2, right, right + 2, w, w + 2)]
        assert len(decompositions[0]) == len(decompositions[2]) == 1
        assert len(decompositions[1]) <= 2 and len(decompositions[3]) <= 2
        all_factors = [p for item in decompositions for p in item]
        assert len(all_factors) == len(set(all_factors))
        if even_center == "u":
            assert factor(u, primes) == (1097, 15193) and factor(w, primes) == (w,)
        else:
            assert factor(w, primes) == (8737, 9719) and factor(u, primes) == (u,)


def main():
    assert CUT**100 < X**49 < (CUT + 1) ** 100
    assert (HIGH + 2) // 5 < CUT**2
    primes = primes_through(isqrt(HIGH + 8))
    large_primes = [p for p in primes if p >= 11]
    all_five = Counter()
    double_hits = []
    for center, factors in five_factor_products(large_primes):
        tail = negatives(center, factors)
        all_five[len(tail)] += 1
        if len(tail) == 2:
            double_hits.append(center)
    assert all_five == {0: 1949, 1: 295, 2: 5}
    assert sorted(double_hits) == [83642009, 83889091, 84378943, 85852811, 85947719]

    tested = 0
    counts = Counter()
    affected = Counter()
    for residue in WHEEL:
        for center in wheel_centers(residue):
            tested += 1
            factors = factor(center, primes)
            if len(factors) % 2 == 0 or len(set(factors)) != len(factors) or min(factors) < 11:
                continue
            tail = negatives(center, factors)
            counts[len(factors), len(tail)] += 1
            if tail:
                assert len(tail) == 1 and tail[0] ** 180 > center**89
                affected[residue] += 1
    assert tested == 7936
    assert counts == {(1, 0): 1919, (3, 0): 1926, (3, 1): 32, (5, 0): 11, (5, 1): 4}
    assert affected == {353: 18, 653: 18}
    check_counterexamples(primes)
    balanced = check_balanced_centers(primes)
    mod_three = check_mod_three(primes)
    print(f"all five-factor centers by number of negative tails: {dict(sorted(all_five.items()))}")
    print(f"wheel integers: {tested}, eligible: {sum(counts.values())}, affected: {dict(affected)}")
    print("Each affected cost is strictly below 1/90. Both parity counterexamples verified.")
    print(f"Balanced w with prime u and Chen b: {balanced}")
    print(f"Squarefree mod-3 log coefficient identities verified: {mod_three}")


if __name__ == "__main__":
    main()
