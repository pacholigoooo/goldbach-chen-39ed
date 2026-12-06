"""Check the two odd quadratic representation counts on the physical fixed-six row."""

from math import isqrt


def smallest_factors(limit):
    least = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least[p] == p:
            for n in range(p * p, limit + 1, p):
                if least[n] == n:
                    least[n] = p
    return least


def factors(n, least):
    result = []
    while n > 1:
        p = least[n]
        result.append(p)
        n //= p
    return result


def odd_representations(limit, coefficient):
    counts = [0] * (limit + 1)
    for x in range(1, isqrt(limit) + 1, 2):
        xx = x * x
        for y in range(1, isqrt((limit - xx) // coefficient) + 1, 2):
            counts[xx + coefficient * y * y] += 1
    return counts


def hard_target(q, least):
    lower = 4 * q // 5
    for p in range(lower + (419 - lower) % 1050, 6 * q // 5 + 1, 1050):
        if least[p] == p and len(factors(p + 2, least)) <= 2:
            x = 7 * q // 6
            n = p + q
            if x + x // 2 < n <= 2 * x and 5 * x // 6 < q < q + 6 <= 7 * x // 8:
                assert n % 1050 == 16
                return x, n, p
    return None


def main():
    limit = 1_000_000
    least = smallest_factors(2 * limit + 10)
    first = odd_representations(limit + 6, 4)
    second = odd_representations(limit + 6, 2)
    examples = {}
    checked = squarefree_count = 0
    for q in range(5, limit + 1, 24):
        t = q + 6
        f0, f6 = factors(q, least), factors(t, least)
        prime = len(f0) == len(f6) == 1
        sqfree = len(set(f0)) == len(f0) and len(set(f6)) == len(f6)
        a, b = first[q], second[t]
        checked += 1
        if sqfree:
            squarefree_count += 1
            expected_a = 2 ** (len(f0) - 1) if all(p % 4 == 1 for p in f0) else 0
            expected_b = 2 ** (len(f6) - 1) if all(p % 8 in (1, 3) for p in f6) else 0
            assert (a, b) == (expected_a, expected_b)
            assert bool(a * b % 2) == prime
            sigma_mod = 1
            for p in f0 + f6:
                sigma_mod = sigma_mod * (1 + pow(p, 3, 16)) % 16
            assert sigma_mod in (0, 8) and (sigma_mod == 8) == prime
        if q % 1050 != 647 or max(len(factors(q + 2, least)), len(factors(q + 8, least))) > 2:
            continue
        kind = None
        if prime:
            kind = "prime pair"
        elif sqfree and a * b > 0:
            kind = "positive even, both composite" if min(len(f0), len(f6)) >= 2 else "positive even, one composite"
        elif not sqfree and a * b % 2:
            kind = "odd without squarefree mask"
        if kind is not None and kind not in examples:
            target = hard_target(q, least)
            if target:
                examples[kind] = (target, q, f0, f6, a, b)
    print(f"q = 5 (mod 24), q <= {limit}: {checked}; squarefree pairs: {squarefree_count}")
    for kind, example in examples.items():
        print(kind, example)
    assert {"prime pair", "positive even, one composite", "positive even, both composite"} <= examples.keys()


if __name__ == "__main__":
    main()
