"""Finite families for the fixed-gap companion counts, with no external libraries."""

from math import gcd


ROWS = range(4, 1050, 6)
STARTS_30 = (53, 101, 227, 947)
STARTS_6 = (5, 101, 227, 251, 257, 647, 5297, 35531)
SHARED_2 = (5, 11, 17, 101, 347)
SHARED_3 = (5, 11, 26171)


def factors(n):
    prime_factors = []
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            prime_factors.append(divisor)
            n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        prime_factors.append(n)
    return prime_factors


def chen(n):
    return factors(n) == [n] and len(factors(n + 2)) <= 2


def check_right(q, require_squarefree):
    assert chen(q) and chen(q + 6), q
    if require_squarefree:
        factors_of_product = [q, q + 6, *factors(q + 2), *factors(q + 8)]
        assert len(set(factors_of_product)) == len(factors_of_product), q


def unit(n):
    return gcd(n, 1050) == 1


def second_companion_factor(row, first_right, second_right):
    prime_left = row - first_right
    other_left = row - second_right
    if not all(map(unit, (prime_left, prime_left + 2, other_left))):
        return 0
    forced = gcd(other_left + 2, 1050)
    return forced if forced in (1, 5, 7) else 0


def shared_rows(starts, length, positions):
    for start in starts:
        for index in range(length):
            check_right(start + 6 * index, require_squarefree=False)
    return {row for row in ROWS for start in starts for index in positions
            if unit(row - start - 6 * index) and unit(row - start - 6 * index + 2)}


def main():
    for gap, starts in ((30, STARTS_30), (6, STARTS_6)):
        for start in starts:
            check_right(start, require_squarefree=True)
            check_right(start + gap, require_squarefree=True)

    assert all(any(second_companion_factor(row, start + 30, start) == 1
                   for start in STARTS_30) for row in ROWS)

    counts_by_residue = []
    for residue in (4, 10, 16, 22, 28):
        counts = dict.fromkeys((1, 5, 7, 0), 0)
        for row in range(residue, 1050, 30):
            options = {second_companion_factor(row, first, second) for a in STARTS_6
                       for first, second in ((a, a + 6), (a + 6, a))}
            choice = next((factor for factor in (1, 5, 7) if factor in options), 0)
            counts[choice] += 1
        counts_by_residue.append(tuple(counts.values()))
    assert counts_by_residue == [(25, 5, 5, 0), (0, 30, 0, 5), (0, 25, 0, 10),
                                 (15, 0, 10, 10), (30, 0, 5, 0)]

    assert len(shared_rows(SHARED_2, 2, (0,))) == 175
    assert len(shared_rows(SHARED_3, 3, (0,))) == 155
    assert len(shared_rows((5, 26171), 3, range(3))) == 175
    assert len(shared_rows((5,), 4, range(4))) == 165
    print("gap 30 covers 175 rows; gap 6 by residue and forced factor", counts_by_residue)
    print("shared-left runs: 175 starts of a pair, 155 starts of a triple,",
          "175 rows in a triple, 165 in a quadruple")


if __name__ == "__main__":
    main()
