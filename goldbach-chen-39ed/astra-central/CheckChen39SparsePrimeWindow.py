"""Check a common genuine Chen right stock for every target of a finite family of scales."""

from math import gcd, isqrt

import numpy as np

from CheckChen39ActualSmallPrimeSupply import (
    WHEEL, physical_rows, primes_through, segmented_factor_rows, squarefree_factors,
)


X_MIN = 10**9
X_ENVELOPE = 1_050_000_000
N_MIN = X_MIN + X_MIN // 2 + 1
N_MAX = 2 * X_ENVELOPE


def right_wheel(n):
    hard = n % 5 in (1, 4)
    if n % 7 in (2, 4):
        return 647 if hard else 311
    return 347 if hard else 11


def common_right_stock(primes):
    stocks = {}
    for b in (11, 311, 347, 647):
        actual = physical_rows(X_MIN, b, primes)
        assert actual == segmented_factor_rows(X_MIN, b, primes)
        stock = []
        for q, _, terminal in actual:
            if not terminal:
                continue
            tags = [q, q + 6] + squarefree_factors(q + 2, primes) + squarefree_factors(q + 8, primes)
            assert len(set(tags)) == len(tags) and q <= 7 * X_MIN // 8
            stock.append((q, tuple(tags)))
        assert stock
        stocks[b] = stock
    return stocks


def left_table(base, size, inverse_table):
    """Classify p prime, p+2 squarefree with at most two prime factors, at stride W."""
    assert gcd(base * (base + 2), WHEEL) == 1
    assert base > 100_000 and base + WHEEL * (size - 1) + 2 < 2**32
    left_prime = np.ones(size, dtype=np.bool_)
    squarefree = np.ones(size, dtype=np.bool_)
    small_factors = np.zeros(size, dtype=np.uint8)
    remainder = base + 2 + WHEEL * np.arange(size, dtype=np.uint32)
    for r, inverse, inverse_sq in inverse_table:
        root = -(base + 2) * inverse % r
        left_prime[-base * inverse % r::r] = False
        small_factors[root::r] += 1
        remainder[root::r] //= r
        square_root = -(base + 2) * inverse_sq % (r * r)
        if square_root < size:
            squarefree[square_root::r * r] = False
    return left_prime & squarefree & (small_factors + (remainder > 1) <= 2)


def cover_row(residue, stock, primes, inverse_table):
    first = N_MIN + (residue - N_MIN) % WHEEL
    last = N_MAX - (N_MAX - residue) % WHEEL
    base = first - stock[-1][0]
    size = (last - stock[0][0] - base) // WHEEL + 1
    valid_left = left_table(base, size, inverse_table)
    # Trial division gives an independent check at both ends and throughout each row.
    for i in sorted({0, size - 1, *(j * (size - 1) // 30 for j in range(31))}):
        p = base + WHEEL * i
        pf = squarefree_factors(p, primes)
        vf = squarefree_factors(p + 2, primes)
        assert bool(valid_left[i]) == (pf is not None and len(pf) == 1 and
                                       vf is not None and len(vf) <= 2)
    missing = np.arange(first, last + 1, WHEEL, dtype=np.uint32)
    count = len(missing)
    sum_q = 0
    minimum = None
    for q, tags in reversed(stock):
        if len(missing) == 0:
            break
        p = missing - q
        accepted = valid_left[(p - base) // WHEEL]
        candidates = p[accepted]
        disjoint = np.ones(len(candidates), dtype=np.bool_)
        for r in tags:
            if WHEEL % r:
                disjoint &= (candidates != r) & ((candidates + 2) % r != 0)
        accepted[accepted] = disjoint
        hits = int(np.count_nonzero(accepted))
        sum_q += q * hits
        if hits:
            minimum = (q, int(missing[np.argmax(accepted)]))
        missing = missing[~accepted]
    return count, missing.tolist(), sum_q, minimum


def main():
    max_left = N_MAX - 5 * X_MIN // 6 + 2
    primes = primes_through(isqrt(max(max_left, 7 * X_MIN // 8 + 8)))
    stocks = common_right_stock(primes)
    inverse = [(p, pow(WHEEL, -1, p), pow(WHEEL, -1, p * p))
               for p in primes if WHEEL % p]
    print("common physical right stock", {b: len(stock) for b, stock in stocks.items()}, flush=True)
    total = checksum = 0
    missed = []
    minima = []
    for row, residue in enumerate(range(4, WHEEL, 6), start=1):
        count, exceptions, sum_q, minimum = cover_row(residue, stocks[right_wheel(residue)], primes, inverse)
        total += count
        checksum += sum_q
        missed.extend(exceptions)
        if minimum is not None:
            minima.append(minimum)
        if row % 35 == 0:
            print("rows", row, "targets", total, "without a common-stock witness", len(missed), flush=True)
    first_target = N_MIN + (4 - N_MIN) % 6
    assert total == (N_MAX - first_target) // 6 + 1
    print("target envelope", N_MIN, N_MAX, "targets", total, "missing", len(missed), "checksum", checksum)
    print("first missing targets", sorted(missed)[:16])
    if not missed:
        minimum_q, at_n = min(minima)
        # Independently verify the best q at a target attaining the minimum.
        verified = []
        for q, tags in stocks[right_wheel(at_n)]:
            p = at_n - q
            pf = squarefree_factors(p, primes)
            vf = squarefree_factors(p + 2, primes)
            if pf is not None and len(pf) == 1 and vf is not None and len(vf) <= 2:
                if not (set(pf + vf) & set(tags)):
                    verified.append(q)
        assert max(verified) == minimum_q
        x_max = min(X_ENVELOPE, (6 * minimum_q - 1) // 5)
        print("lower bound on largest right witness", minimum_q, "attained at", at_n)
        print("verified every integer scale", X_MIN, x_max, "number of scales", x_max - X_MIN + 1)


if __name__ == "__main__":
    main()
