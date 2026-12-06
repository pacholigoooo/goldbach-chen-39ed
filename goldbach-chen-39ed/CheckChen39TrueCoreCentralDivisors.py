"""Check the two short divisor polynomials on actual finite Chen rows."""

from collections import Counter
from itertools import combinations
from math import isqrt, prod


def primes_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [n for n, yes in enumerate(sieve) if yes]


def factors(value, primes):
    result = []
    for prime in primes:
        if prime * prime > value:
            break
        while value % prime == 0:
            result.append(prime)
            value //= prime
    if value > 1:
        result.append(value)
    return result


def is_chen(value, primes):
    return len(factors(value, primes)) == 1 and len(factors(value + 2, primes)) <= 2


def signed_divisors(prime_list):
    for size in range(len(prime_list) + 1):
        for chosen in combinations(prime_list, size):
            yield prod(chosen), (-1) ** size, frozenset(chosen)


def linear_form(chosen, prime_lists):
    # In each center eliminate its last variable using that the shares sum to 1.
    terms = {0: 1}
    for primes in prime_lists:
        last = int(primes[-1] in chosen)
        terms[0] -= last
        for prime in primes[:-1]:
            terms[prime] = last - int(prime in chosen)
    return [(index, weight) for index, weight in terms.items() if weight]


def check_point(u, w, prime_lists, low, high):
    divisors = list(signed_divisors(prime_lists[0] + prime_lists[1]))
    central = {d for d, _, _ in divisors if low <= d <= high}
    if central != {u, w}:
        return None
    first, second = Counter(), Counter()
    for d, sign, chosen in divisors:
        if d > low:
            continue
        terms = linear_form(chosen, prime_lists)
        for i, a in terms:
            first[i] += sign * a
            for j, b in terms:
                second[tuple(sorted((i, j)))] += sign * a * b
    nonzero_first = {i: v for i, v in first.items() if v}
    nonzero_second = {ij: v for ij, v in second.items() if v}
    is_true = all(len(primes) == 1 for primes in prime_lists)
    if is_true:
        assert nonzero_first == {0: 1} and nonzero_second == {(0, 0): 1}
    else:
        assert not (nonzero_first and nonzero_second)
    return is_true


def verify(base, branch):
    x = base**8
    low, high = base**7, base**9
    target_row, right_row = (16, 647) if branch == "A" else (10, 53)
    n = 7 * x // 4
    n -= (n - target_row) % 1050
    primes = primes_to(isqrt(n + 8) + 1)
    lower = 5 * x // 6 + (1 if branch == "A" else 7)
    upper = 7 * x // 8 - (6 if branch == "A" else 0)
    counts = Counter()
    start = lower + (right_row - lower) % 1050
    for q in range(start, upper + 1, 1050):
        b = q if branch == "A" else q + 6
        if not is_chen(b, primes) or not is_chen(n - q, primes):
            continue
        w = q + 6 if branch == "A" else q
        u = (w + 2) // 5
        assert 5 * u - 2 == w
        prime_lists = (factors(u, primes), factors(w, primes))
        all_primes = prime_lists[0] + prime_lists[1]
        if len(set(all_primes)) != len(all_primes):
            continue
        counts["bank"] += 1
        true_before = all(len(ps) == 1 for ps in prime_lists)
        if true_before:
            assert is_chen(q, primes) and is_chen(q + 6, primes)
            counts["true"] += 1
        result = check_point(u, w, prime_lists, low, high)
        if result is not None:
            counts["kept"] += 1
            counts["true_kept"] += int(result)
    assert counts["true"] == counts["true_kept"]
    return (x, n, branch, right_row, counts["bank"], counts["kept"], counts["true"])


if __name__ == "__main__":
    print("X n branch q_mod_1050 squarefree_bank central_gap true")
    for base in [8, 10, 14]:
        for branch in ["A", "B"]:
            print(*verify(base, branch), flush=True)
