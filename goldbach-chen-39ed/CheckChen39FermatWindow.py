"""Exact finite checks of the full 39ed window and both modular tests."""

from math import gcd, isqrt

import numpy as np


BASES = (2, 3)


def integer_root(x, degree):
    lo, hi = 0, 1 << ((x.bit_length() + degree - 1) // degree)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**degree <= x:
            lo = mid
        else:
            hi = mid
    return hi if hi**degree <= x else lo


def sieves(limit):
    index_type = np.int32 if limit <= np.iinfo(np.int32).max else np.int64
    least = np.arange(limit + 1, dtype=index_type)
    for p in range(2, isqrt(limit) + 1):
        if least[p] == p:
            block = least[p * p::p]
            np.minimum(block, p, out=block)
    prime = np.ones(limit + 1, dtype=bool)
    prime[:2] = False
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = False
    omega = np.zeros(limit + 1, dtype=np.uint8)
    for p in map(int, np.flatnonzero(prime)):
        power = p
        while power <= limit:
            omega[power::power] += 1
            power *= p
    assert np.array_equal(least[2:] == np.arange(2, limit + 1), prime[2:])
    return least, prime, omega


def distinct_factors(m, least):
    while m > 1:
        p = int(least[m])
        yield p
        while m % p == 0:
            m //= p


def near_one(residue, modulus, width):
    delta = (residue - 1) % modulus
    return min(delta, modulus - delta) <= width


def matches(modulus, exponent, width):
    return all(near_one(pow(a, exponent, modulus), modulus, width) for a in BASES)


def literal_gcd_test(m, jwidth, width):
    for j in range(-jwidth, jwidth + 1):
        u, v = (pow(a, m - 1 + j, m) for a in BASES)
        for b in range(1 - width, 2 + width):
            partial = gcd(m, u - b)
            for c in range(1 - width, 2 + width):
                if gcd(partial, v - c) > 1:
                    return True
    return False


def modular_masks(x, least, prime):
    z, jwidth, width = (integer_root(x, k) for k in (5, 30, 30))
    assert z > max(BASES) and jwidth + 1 < z
    strong = np.zeros(len(prime), dtype=bool)
    weak = strong.copy()
    strong[:z + 1] = weak[:z + 1] = prime[:z + 1]
    for m in range(z + 1, len(prime)):
        if least[m] <= z:
            continue
        exponents = range(m - 1 - jwidth, m + jwidth)
        strong[m] = any(matches(m, exponent, width) for exponent in exponents)
        weak[m] = any(matches(p, exponent, width)
                      for p in distinct_factors(m, least) for exponent in exponents)
        if m <= 8192 or m % 127 == 2:
            assert weak[m] == literal_gcd_test(m, jwidth, width)
    assert np.all(~prime | strong) and np.all(~strong | weak)
    return strong, weak, (z, jwidth, width)


def at_most_two(mask):
    limit = len(mask) - 1
    result = mask.copy()
    result[1] = True
    for a in map(int, np.flatnonzero(mask[:isqrt(limit) + 1])):
        bs = np.flatnonzero(mask[a:limit // a + 1]) + a
        result[a * bs] = True
    return result


def all_rows(prime_mask, two_mask, endpoint):
    chen = prime_mask[:-2] & two_mask[2:]
    rights = np.flatnonzero(chen[:endpoint + 1] & chen[6:endpoint + 7])
    count_type = np.int32 if endpoint + 1 <= np.iinfo(np.int32).max else np.int64
    counts = np.zeros(endpoint + 1, dtype=count_type)
    for q in map(int, rights):
        counts[q:] += chen[:endpoint + 1 - q]
    return counts, len(rights)


def sparse_kernel_receipt(x, least, prime):
    boundary = 2 * x + 8
    z = integer_root(x, 5)
    root = integer_root(x * x, 15)
    length = root + int(root**15 < x * x)
    assert length <= z
    rough = (np.flatnonzero(least > z)).astype(np.int64)
    coords = [np.fromiter(((pow(a, int(m - 1), int(m)) - 1) % m for m in rough),
                          dtype=np.int64, count=len(rough)) for a in BASES]
    nonzero = (coords[0] != 0) | (coords[1] != 0)
    moduli = rough[nonzero]
    u, v = (coord[nonzero] for coord in coords)
    assert np.all(moduli // np.gcd(np.gcd(moduli, u), v) > z)
    # Choosing the direction uses only the rough gate, remainders and B/m.
    # An upper fixed-point bound for Fejer follows from |sin(pi t)| >= 2||t||.
    scale = 2**20
    entry_bound = (scale + 4 * length**2) * boundary**2
    sum_bound = scale * boundary * (1 + boundary.bit_length())
    if max(entry_bound, sum_bound) > np.iinfo(np.int64).max:
        moduli, u, v = (arr.astype(object) for arr in (moduli, u, v))
    fees = boundary // moduli
    numerator = scale * moduli**2
    best = None
    for a in (1, 3, 5, 9, 16, 27, 64, 127):
        for b in (2, 7, 11, 19, 39, 75, 128, 241):
            residue = (a * u + b * v) % moduli
            dist = np.minimum(residue, moduli - residue)
            denom = 4 * length**2 * dist**2
            units = np.full(len(moduli), scale, dtype=moduli.dtype)
            nz = denom > 0
            units[nz] = np.minimum(scale, (numerator[nz] + denom[nz] - 1) // denom[nz])
            candidate = (int(fees @ units), a, b)
            if best is None or candidate < best:
                best = candidate
    amount, a, b = best
    zero_bad = rough[~nonzero & ~prime[rough]]
    zero_fee = int((boundary // zero_bad).sum())
    rounded_upper = (amount + scale - 1) // scale
    print(f"  sparse L={length} direction=({a},{b}) nonzero_cost<={rounded_upper} "
          f"exact_zero_cost={zero_fee} full_composite_cost<={rounded_upper + zero_fee}")


def complete_period_check():
    # A nonzero residue vector may have non-unit coordinates (e.g. m=25).
    for m in (25, 35, 49, 77, 91, 121, 143, 169):
        u, v = ((pow(a, m - 1, m) - 1) % m for a in BASES)
        g = gcd(m, u, v)
        period = m // g
        assert period >= 5
        h = np.arange(m, dtype=np.int32)
        histogram = np.bincount(((u*h[:, None] + v*h) % m).ravel(), minlength=m)
        assert np.all(histogram[::g] == m * g)
        assert np.count_nonzero(histogram) == period
        assert all(i == j for i in range(5) for j in range(5) if (i-j) % period == 0)


def run(x):
    endpoint = 2 * x
    least, prime, omega = sieves(endpoint + 8)
    strong, weak, parameters = modular_masks(x, least, prime)
    true_two = omega <= 2
    true_two[0] = False
    assert np.array_equal(true_two, at_most_two(prime))
    true, right_count = all_rows(prime, true_two, endpoint)
    lo = x + x // 2 + 1
    targets = range(lo + (4 - lo) % 6, endpoint + 1, 6)
    on_targets = true[targets.start:targets.stop:6]
    assert len(targets) == len(on_targets)
    for n in (4, 10, 16, 46, 226, targets[0], targets[len(targets) // 2], targets[-1]):
        literal = sum(
            1 for q in range(n + 1)
            if prime[n-q] and omega[n-q+2] <= 2 and prime[q] and omega[q+2] <= 2
            and prime[q+6] and omega[q+8] <= 2
        )
        assert true[n] == literal
    print(f"X={x} z,j,H={parameters} targets={len(targets)} true_rows={np.count_nonzero(on_targets)} "
          f"true_sum={on_targets.sum()} true_min={on_targets.min()} right_values={right_count}")
    previous = true
    for label, mask in (("strong", strong), ("weak", weak)):
        two = at_most_two(mask)
        false = np.flatnonzero(mask & ~prime)
        multiples = np.zeros(len(mask), dtype=bool)
        for e in map(int, false):
            multiples[e::e] = True
        assert np.all(~(two ^ true_two) | multiples)
        counts, rights = all_rows(mask, two, endpoint)
        assert np.all(previous <= counts)
        previous = counts
        extra = counts - true
        assert extra.max() <= 6 * np.count_nonzero(multiples)
        # Count each row's right coordinates directly on selected rows, including both endpoints.
        for n in (4, 10, targets[0], targets[len(targets) // 2], targets[-1]):
            qs = np.arange(n + 1)
            left = n - qs
            affected = np.count_nonzero(multiples[left] | multiples[left + 2]
                                        | multiples[qs] | multiples[qs + 2]
                                        | multiples[qs + 6] | multiples[qs + 8])
            assert extra[n] <= affected
        gain = extra[targets.start:targets.stop:6]
        clean, _ = all_rows(mask & ~multiples, two & ~multiples, endpoint)
        assert np.all(clean <= true)
        clean_min = clean[targets.start:targets.stop:6].min()
        print(f"  {label} false_prime={len(false)} examples={false[:4].tolist()} "
              f"bad_multiples={np.count_nonzero(multiples)} false_p2={np.count_nonzero(two & ~true_two)} "
              f"right_values={rights} extra_sum={gain.sum()} extra_max={gain.max()} "
              f"n_extra_max={targets[int(gain.argmax())]} clean_min={clean_min}")
    sparse_kernel_receipt(x, least, prime)
    if x == 2**15:
        m = 47 * 73
        assert 2 < 7 < int(least[m])
        assert not any(matches(p, m - 1 + j, 0)
                       for p in (47, 73) for j in range(-2, 3))
        assert all(any(pow(a, m - 1 + j, 73) == 1 for j in range(-2, 3))
                   for a in BASES)


def zero_frequency_counterexample():
    # These two congruence lanes fit in a cyclic group of order 256 without aliasing.
    _, prime, omega = sieves(1_100_008)
    def chen(t):
        return prime[t] and omega[t + 2] <= 2

    def first(lo, residue):
        return lo + (residue - lo) % 1050

    lp, rq = first(1_000_001, 209), first(833_334, 347)
    left = {p for p in range(lp, 1_100_001, 1050) if chen(p)}
    right = {q for q in range(rq, 874_993, 1050) if chen(q) and chen(q + 6)}
    assert len(left) == 17 and right == {840347}
    assert (1_100_000 - lp) // 1050 + (874_992 - rq) // 1050 < 256
    for n, idx, expected in ((1_900_006, 62, 0), (1_902_106, 64, 1)):
        assert n == lp + rq + 1050 * idx
        assert sum(n-q in left for q in right) == expected
    print("X=1000000 lane convolution in Z/256Z: constant=17/256; rows 62,64 = 0,1")


if __name__ == "__main__":
    complete_period_check()
    for scale in (2**15, 2**17):
        run(scale)
    zero_frequency_counterexample()
