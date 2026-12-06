"""Check 39ed's symmetric pairing, actual sign examples, and B energy."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product

from Chen39Hard16SignedPoolCheck import least_factors


def real_stocks(points):
    factors = least_factors(5 * max(points, default=5) + 8)

    def prime(n):
        return n >= 2 and factors[n] == n

    def chen(n):
        return prime(n) and (
            prime(n + 2) or prime((n + 2) // factors[n + 2])
        )

    c = {t for t in points if prime(t) and prime(5 * t - 2)}
    d = {t for t in points if chen(5 * t + 4)}
    a = {t for t in c if chen(5 * t - 8)}
    return a, c & d, c, d


def convolution(left, right):
    return Counter(u + v for u, v in product(left, right))


def check_symmetry(a, b, c, d):
    v_counts = {}
    u_counts = Counter()
    for u, v in product(c, d):
        if u in a or v in b:
            u_counts[u + v] += 1
            v_counts.setdefault(u + v, set()).add(tuple(sorted((u, v))))

    ad, cb, ab, bb = (
        convolution(*pair) for pair in ((a, d), (c, b), (a, b), (b, b))
    )
    for s in ad.keys() | cb.keys() | ab.keys() | bb.keys():
        diagonal = int(s % 2 == 0 and s // 2 in b)
        assert u_counts[s] == ad[s] + cb[s] - ab[s]
        assert 2 * len(v_counts.get(s, ())) == 2 * u_counts[s] - bb[s] + diagonal
        assert 2 * u_counts[s] >= ad[s] + cb[s]

    assert sum(u_counts.values()) == len(a) * (len(d) - len(b)) + len(c) * len(b)
    assert sum(len(v) for v in v_counts.values()) == (
        sum(u_counts.values()) - len(b) * (len(b) - 1) // 2
    )
    return u_counts, bb


def check_sign_examples():
    a, b, c, d = real_stocks(range(5, 30, 6))
    assert (a, b, c, d) == (
        {5, 11, 23}, {5, 11, 17}, {5, 11, 17, 23}, {5, 11, 17, 29}
    )
    u, bb = check_symmetry(a, b, c, d)
    h0 = convolution(c, d)
    assert (h0[46], u[46], u[52], u[58]) == (1, 0, 1, 0)
    assert (105 < 106 <= 140) and bb[22] == 3
    assert 225 < 226 < 256 <= 300
    f = {t: Fraction(t in a) - Fraction(3, 4) for t in c}
    g = {t: Fraction(t in b) - Fraction(3, 4) for t in d}
    assert sum(f[t] * f.get(22 - t, 0) for t in f) == Fraction(-5, 16)
    assert sum(f[t] * g.get(46 - t, 0) for t in f) == Fraction(9, 16)


def check_roots(limit):
    factors = least_factors(limit)
    roots = (0, 2, -4, -6)
    diffs = Counter(u - v for u, v in product(roots, repeat=2))
    assert set(diffs) == {0, -2, 2, -4, 4, -6, 6, -8, 8}
    tested = 0
    for ell in range(17, limit + 1):
        if factors[ell] != ell:
            continue
        r = {a % ell for a in roots}
        for h in range(ell):
            shifted = {(a - 5 * h) % ell for a in roots}
            expected = sum(k for d, k in diffs.items() if (d + 5 * h) % ell == 0)
            assert len(r & shifted) == expected
            assert 4 <= len(r | shifted) <= 8
            tested += 1
    return tested


def check_rectangle(x):
    n = x // 2
    t_low = n + n // 2
    points = [u for u in range(5, 2 * n // 5 + 1, 6) if t_low + 10 <= 5 * u + 4 <= 2 * n]
    a, b, c, d = real_stocks(points)
    u_counts, bb = check_symmetry(a, b, c, d)
    assert all(x + x // 2 < 5 * s - 4 <= 2 * x and (5 * s - 4) % 30 == 16
               for s in u_counts)
    diffs = Counter(u - v for u, v in product(b, repeat=2))
    assert diffs[0] == len(b)
    assert sum(n * n for n in bb.values()) == sum(n * n for n in diffs.values())
    assert sum(bb.values()) == len(b) ** 2
    return len(a), len(b), len(c), len(d), len(bb)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--scale", default=100_000, type=int)
    parser.add_argument("--prime-limit", default=503, type=int)
    args = parser.parse_args()
    check_sign_examples()
    cases = check_roots(args.prime_limit)
    a_size, b_size, c_size, d_size, b_targets = check_rectangle(args.scale)
    print(f"root_checks={cases} rect_A={a_size} rect_B={b_size} rect_C={c_size} "
          f"rect_D={d_size} rect_BplusB={b_targets} sign_examples=pass")

