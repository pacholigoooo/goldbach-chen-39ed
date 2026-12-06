"""Test the cofactor score and the two distinct label cutoffs on actual integers."""

from collections import Counter
from math import prod

from Chen39HigherPrimeCoverSearch import smallest_factors_and_omega


def factors(value, least):
    result = []
    while value > 1:
        prime = least[value]
        result.append(prime)
        value //= prime
    return result


def trial_factors(value):
    result = []
    divisor = 2
    while divisor*divisor <= value:
        while value % divisor == 0:
            result.append(divisor)
            value //= divisor
        divisor += 1 if divisor == 2 else 2
    if value > 1:
        result.append(value)
    return result


def test_product(u, t, entries, k):
    cofactor = u*t // entries[0]
    return cofactor >= 2 and cofactor < k*k*entries[1]**2


def prime_test(value, entries, k):
    return bool(entries) and value < k*k*entries[0]**2


def companion_test(value, entries, k):
    return (prime_test(value, entries, k)
            or prime_test(value//entries[0], entries[1:], k))


def close_prime_test(value, entries, denominator):
    """Use the exact squared-ratio bound 1 + 1/denominator."""
    return bool(entries) and denominator*value < (denominator+1)*entries[0]**2


def close_companion_test(value, entries, denominator):
    return (close_prime_test(value, entries, denominator)
            or close_prime_test(value//entries[0], entries[1:], denominator))


def verify_unsigned_pairs(least):
    checked = Counter()
    for a in range(2, 302):
        for b in range(2, 420):
            small, large = sorted((a, b))
            ratio_bound = (large+small-1)//small
            entries = factors(a*b, least)
            prime_pair = least[a] == a and least[b] == b
            for k in (1, 2, 3, 4, 5, 7):
                if ratio_bound*k*k >= entries[0]:
                    continue
                assert test_product(a, b, entries, k) == prime_pair
                checked["eligible"] += 1
                checked["above-signed-scale"] += int(k**8 > a*b)
    return checked


def verify_companion(least):
    checked = Counter()
    for value in range(2, 180_001):
        entries = factors(value, least)
        if len(set(entries)) == len(entries):
            for den in (1, 4, 64, 1024):
                near = len(entries) >= 2 and den*(entries[-1]-entries[-2]) < entries[-2]
                assert close_prime_test(value, entries, den) == (
                    len(entries) == 1 or len(entries) == 2 and near)
                assert close_companion_test(value, entries, den) == (
                    len(entries) <= 2 or len(entries) == 3 and near)
                checked["close-ratios"] += 1
        for k in (1, 2, 3, 4):
            if k**8 > value:
                continue
            passed = companion_test(value, entries, k)
            if len(entries) <= 2:
                assert passed
            if passed and len(entries) > 2:
                assert len(entries) == 3 and entries[2] < k*k*entries[1]
                checked["false-triples"] += 1
            if k == 1:
                assert passed == (len(entries) <= 2)
            checked["eligible"] += 1
    return checked


def verify_scores(least):
    checked = Counter()
    out_of_range = None
    for u in range(11, 300_000, 30):
        t = 5*u-2
        left, right = factors(u, least), factors(t, least)
        entries = sorted(left+right)
        if u < 4000 or u % 3000 == 11:
            assert entries == trial_factors(u*t)
            checked["direct-product"] += 1
        both = len(left) == len(right) == 1
        for k in (1, 2, 3, 4, 5, 7, 8, 12, 16, 20, 28, 32):
            passed = test_product(u, t, entries, k)
            score = int(passed)*(1+(-1)**len(entries))
            if k**8 <= u*t:
                assert not passed or len(entries) <= 3
                assert score == 2*int(both)
                checked["scale"] += 1
            elif (out_of_range is None and not both and score == 2
                  and len(set(entries)) == len(entries)):
                out_of_range = (u, t, k, tuple(left), tuple(right))
            if len(left) == 1 and len(right) == 2 and 2*k*k < u:
                assert passed == (right[0] < 5*k*k)
                checked["t-tag"] += 1
            if len(left) == 2 and len(right) == 1:
                assert passed == (5*left[0] <= k*k)
                checked["u-tag"] += 1
    assert out_of_range is not None
    return checked, out_of_range


def verify_target(n, x, k, least, omega):
    hard = n % 5 in (1, 4)
    wheel = ((647 if hard else 311) if n % 7 in (2, 4) else (347 if hard else 11))
    left = 5*x//6 + 1
    start = left + (wheel-left) % 1050
    counts = Counter()
    for q in range(start, 7*x//8+1, 1050):
        p, t = n-q, q+6
        center = (q+8)//5 if hard else q
        assert not hard or q+8 == 5*center
        assert k**8 <= t*center
        if omega[p] != 1 or omega[p+2] > 2:
            continue
        physical = [p, p+2, q, q+2, t, q+8]
        labels = [v for a in physical for v in factors(a, least)]
        if len(labels) != len(set(labels)):
            continue
        entries = sorted(factors(center, least)+factors(t, least))
        passed = test_product(center, t, entries, k)
        score = int(passed)*(1+(-1)**len(entries))
        counts["p-Chen"] += 1
        counts["cofactor-pass"] += int(passed)
        for scale in (1, 5):
            assert scale**8 <= q
            first = (prime_test(q, factors(q, least), scale) if hard
                     else companion_test(q+8, factors(q+8, least), scale))
            test_w = companion_test(q+2, factors(q+2, least), scale)
            counts[f"upper-{scale}"] += score//2 * int(first and test_w)
        if omega[q] == 1 and omega[q+2] <= 2:
            counts["p,q-Chen"] += 1
        for den in (4, 64):
            first = (close_prime_test(q, factors(q, least), den) if hard
                     else close_companion_test(q+8, factors(q+8, least), den))
            second = close_companion_test(q+2, factors(q+2, least), den)
            counts[f"close-{den}"] += score//2 * int(first and second)
        other = (omega[q+2] <= 2 and (omega[q] == 1 if hard else omega[q+8] <= 2))
        true_right = omega[q] == omega[t] == 1 and max(omega[q+2],omega[q+8]) <= 2
        assert score*int(other) == 2*int(true_right)
        counts["literal"] += int(true_right)
        counts["literal-score"] += score*int(other)
    assert counts["literal-score"] == 2*counts["literal"]
    assert counts["upper-1"] == counts["literal"] <= counts["upper-5"]
    assert counts["literal"] <= counts["close-64"] <= counts["close-4"] <= counts["upper-5"]
    return counts


if __name__ == "__main__":
    smallest, order = smallest_factors_and_omega(1_750_100)
    print("unsigned comparable pairs:", dict(verify_unsigned_pairs(smallest)))
    print("companion tests:", dict(verify_companion(smallest)))
    checks, example = verify_scores(smallest)
    print("scale and cutoff tests:", dict(checks), "outside-scale example:", example)
    assert prod(example[3]) == example[0] and prod(example[4]) == example[1]
    assert trial_factors(example[0]*example[1]) == sorted(example[3]+example[4])
    assert (930 + 930//2 < 1456 <= 2*930 and 1456 % 30 == 16 and 659+797 == 1456
            and 5*930//6 < 797 <= 7*930//8 and 797+8 == 5*161)
    assert [trial_factors(a) for a in (659,661,797,799,803,805)] == [
        [659],[661],[797],[17,47],[11,73],[5,7,23]]
    totals = Counter()
    for target in range(1_550_026, 1_750_026, 30):
        assert target % 30 == 16
        current = verify_target(target, 1_000_000, 20, smallest, order)
        totals.update(current)
        totals["hit-targets"] += int(current["literal"] > 0)
    assert 0 < totals["literal"] < totals["cofactor-pass"] < totals["p-Chen"]
    print("original targets:", len(range(1_550_026, 1_750_026, 30)), dict(totals))
    for row in (4, 10, 16, 22, 28):
        samples = Counter()
        for target in range(1_650_000+row, 1_710_000, 30):
            current = verify_target(target, 1_000_000, 20, smallest, order)
            samples.update(current)
            samples["hit-targets"] += int(current["literal"] > 0)
        assert samples["literal-score"] == 2*samples["literal"] > 0
        print("row", row, "hits, representations, relaxed count:",
              samples["hit-targets"], samples["literal"], samples["upper-5"])
