"""Finite checks of the one-base right test and the Bonferroni mask."""

from array import array
from bisect import bisect_right
from math import comb, isqrt


def smallest_factors(limit):
    factor = array("I", range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if factor[prime] == prime:
            for n in range(prime * prime, limit + 1, prime):
                if factor[n] == n:
                    factor[n] = prime
    return factor


def classify(limit, cutoff, factor, omega):
    accepted = bytearray(limit + 1)
    for n in range(2, limit + 1):
        accepted[n] = factor[n] == n or (
            factor[n] > cutoff and pow(2, n - 1, n) == 1
        )
    candidates = [n for n in range(2, limit + 1) if accepted[n]]
    companion = accepted.copy()
    for i, a in enumerate(candidates):
        if a * a > limit:
            break
        for j in range(i, bisect_right(candidates, limit // a)):
            companion[a * candidates[j]] = 1

    true_count = 0
    test_count = 0
    example_rows = {}
    admissible_true = admissible_test = 0
    for q in range(2, limit - 7):
        truth = (factor[q] == q, factor[q+6] == q+6, omega[q+2] <= 2, omega[q+8] <= 2)
        tests = (accepted[q], accepted[q+6], companion[q+2], companion[q+8])
        if all(truth):
            true_count += 1
            assert all(tests)
            admissible_true += q % 6 == 5
        if not all(tests):
            continue
        test_count += 1
        admissible_test += q % 6 == 5
        failed = [k for k, ok in enumerate(truth) if not ok]
        if not failed:
            continue
        for k in failed:
            value = q + (0, 6, 2, 8)[k]
            # Every overcount is charged to a divisor that passes as a prime.
            if accepted[value]:
                assert factor[value] < value
            else:
                assert any(value % a == 0 and accepted[a] and accepted[value // a]
                           and (factor[a] < a or factor[value // a] < value // a)
                           for a in range(2, isqrt(value) + 1))
        key = tuple(failed)
        if q % 6 == 5 and key not in example_rows:
            x = 7*q // 6
            first = x + x//2 + 1 - q
            last = min(2*x - q, limit-2)
            p0 = first + ((16-q-first) % 1050)
            for p in range(p0, last+1, 1050):
                if factor[p] == p and p > cutoff and omega[p+2] <= 2 and factor[p+2] > cutoff:
                    assert 5*x//6 < q <= 7*x//8
                    example_rows[key] = (x, p+q, p, q)
                    break
    return true_count, test_count, admissible_true, admissible_test, example_rows


def check_bonferroni():
    for m in range(0, 13, 2):
        for h in range(45):
            value = sum((-1)**j * comb(h, j) for j in range(m + 1))
            assert 0 <= value - int(h == 0) <= comb(h, m + 1)
            assert comb(h, m)**2 == sum(comb(h, j) * comb(j, m) * comb(m, 2*m-j)
                                         for j in range(m, 2*m + 1))


if __name__ == "__main__":
    limit = 2_000_008
    factor = smallest_factors(limit)
    omega = bytearray(limit + 1)
    for n in range(2, limit + 1):
        omega[n] = omega[n // factor[n]] + 1
    check_bonferroni()
    for cutoff in (5, 13, 31, 61):
        actual, passed, row_true, row_passed, examples = classify(limit, cutoff, factor, omega)
        print(f"T={cutoff}, q<=2000000, true={actual}, passed={passed}, "
              f"false={passed-actual}, q=5 mod 6: {row_true}/{row_passed}, "
              f"hard_row_examples_(X,n,p,q)={examples}")
