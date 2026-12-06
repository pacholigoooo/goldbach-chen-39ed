"""Count the rank-four norm score on actual integers in the frozen windows."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt, prod
from random import Random


X = 10**8
CUTOFF = 11
PER_ROW = 40


def primes_through(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for k in range(2, isqrt(limit) + 1):
        if flags[k]:
            start = k * k
            flags[start::k] = b"\x00" * ((limit - start) // k + 1)
    return [k for k, flag in enumerate(flags) if flag]


PRIMES = primes_through(isqrt(2 * X + 10))


def prime(n):
    # Fermat rejection is only a shortcut. Every survivor is checked by division.
    if n == 2:
        return True
    if n < 2 or n % 2 == 0 or pow(2, n - 1, n) != 1:
        return False
    for p in PRIMES:
        if p * p > n:
            return True
        if n % p == 0:
            return False
    return True


def factors(n):
    result = []
    for p in PRIMES:
        if p * p > n:
            break
        while n % p == 0:
            result.append(p)
            n //= p
    if n > 1:
        result.append(n)
    return tuple(result)


def rough_squarefree(ps):
    return ps and ps[0] > CUTOFF and len(set(ps)) == len(ps)


def candidates(seed, shift):
    lo, hi = 5 * X // 6, 7 * X // 8
    row = next(k for k in range(seed, 4200, 1050) if k % 8 == 5)
    lo_q = lo + (6 if shift == 2 else 0)
    for q in range(lo_q + 1 + (row - lo_q - 1) % 4200, hi - 5, 4200):
        assert (q + shift) % 5 == 0
        if not prime(q):
            continue
        t = factors(q + 6)
        if not (rough_squarefree(t) and len(t) <= 4 and all(p % 8 in (1, 3) for p in t)):
            continue
        assert prod(t) == q + 6
        u = factors((q + shift) // 5)
        v = factors(q + 10 - shift)
        if rough_squarefree(u) and rough_squarefree(v):
            yield q, t, len(u) == 1 and len(v) <= 2


def right_row(n):
    if n % 30 in (4, 16, 28):
        return (647 if n % 7 in (2, 4) else 347), 8
    return (653 if n % 7 in (1, 3) else 353), 2


def physical_targets():
    residue_classes = [r for r in range(210) if r % 6 == 4]
    lo, hi = X + X // 2, 2 * X
    for r in residue_classes:
        first = lo + 1 + (r - lo - 1) % 210
        count = 1 + (hi - first) // 210
        for j in range(PER_ROW):
            yield first + 210 * ((2 * j + 1) * count // (2 * PER_ROW))


def same_role_smaller_factors(t, modulus):
    role = prod(t) % modulus
    return all(p % modulus in (role, -role % modulus) for p in t[:-1])


def scores(counts):
    n1, n2, n3, n4 = counts
    return n1 - 8 * n3 - 48 * n4, 14 * n1 - n3


def unit_square(a, factors_t):
    return all(pow(a, (p - 1) // 2, p) == 1 for p in factors_t)


def paired_numerator(a, b, factors_t):
    left = unit_square(a, factors_t) or unit_square(2 * a, factors_t)
    right = unit_square(b, factors_t) or unit_square(2 * b, factors_t)
    return 16 * left * right - 5 * (left + right) + 1


def check_sampled_tests(banks):
    height = 215_443
    assert height**3 <= X**2 < (height + 1)**3
    random = Random(39)
    sample = [(random.randint(1, height), random.randint(1, height)) for _ in range(128)]
    for name, counts in banks.items():
        numerators = [
            sum(weight * paired_numerator(a, b, t) for t, weight in counts.items())
            for a, b in sample
        ]
        print(name, "128 square-test sums times 7: min, max, mean",
              min(numerators), max(numerators), Fraction(sum(numerators), len(sample)))


def main():
    for rank, expected in enumerate((1, 0, Fraction(-1, 14), 0), 1):
        x = Fraction(1, 2 ** (rank - 1))
        assert (2 * x - 1) * (8 * x - 1) / 7 == expected

    bank = {(r, h): tuple(candidates(r, h)) for r, h in ((347, 8), (647, 8), (353, 2), (653, 2))}
    targets = tuple(physical_targets())
    print("X, cutoff prime, targets:", X, CUTOFF, len(targets))
    print("q bank before true-left condition:", {row: len(points) for row, points in bank.items()})

    totals = defaultdict(lambda: [0] * 4)
    signs = defaultdict(lambda: [0] * 3)
    test_banks = {"base": Counter(), "true companions": Counter()}
    failed_example = None
    for n in targets:
        seed, shift = right_row(n)
        target = defaultdict(lambda: [0] * 4)
        for q, t, companions in bank[seed, shift]:
            p = n - q
            if not prime(p) or len(factors(p + 2)) > 2:
                continue
            r = len(t) - 1
            target["base"][r] += 1
            test_banks["base"][t] += 1
            for modulus in (16, 64):
                if same_role_smaller_factors(t, modulus):
                    target[f"role {modulus}"][r] += 1
            if companions:
                target["true companions"][r] += 1
                test_banks["true companions"][t] += 1
                if same_role_smaller_factors(t, 16):
                    target["true companions + role 16"][r] += 1
        for group in ("base", "role 16", "role 64", "true companions", "true companions + role 16"):
            counts = target[group]
            for rank, count in enumerate(counts):
                totals[group][rank] += count
            score, score14 = scores(counts)
            signs[group][(score14 > 0) - (score14 < 0) + 1] += 1
            if group == "base" and failed_example is None and score < 0 < score14:
                failed_example = n, tuple(counts), score, score14
        assert target["base"][0] == target["role 16"][0] == target["role 64"][0]
        assert target["true companions"][0] == target["true companions + role 16"][0]

    for group, counts in totals.items():
        old, score14 = scores(counts)
        print(group, "ranks", tuple(counts), "old", old, "14*score", score14,
              "targets (-,0,+)", tuple(signs[group]))
    print("first target with opposite signs:", failed_example)
    check_sampled_tests(test_banks)


if __name__ == "__main__":
    main()
