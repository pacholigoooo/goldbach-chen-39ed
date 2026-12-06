"""在同一真实目标上，以完整抽取顺序及有理数对数区间复核三种补回量。"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import isqrt, prod

from 核验一亿物理窗的轴负项 import CUT, HIGH, LOW, factor, primes_through, wheel_centers


BASE = 10**12
ONE = (BASE, BASE)
ZERO = (0, 0)
TARGET = 150_000_004


def ceil_ratio(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def log_series(z):
    """Bound 2 atanh(z). All arguments lie in [0,1/3]."""
    total = Fraction(0)
    power = z
    for i in range(18):
        total += 2 * power / (2 * i + 1)
        power *= z * z
    return total, total + 2 * power / (37 * (1 - z * z))


LOG_TWO = log_series(Fraction(1, 3))


@cache
def log_bounds(value):
    k = value.bit_length() - 1
    tiny = log_series(Fraction(value - 2**k, value + 2**k))
    lower = BASE * (k * LOG_TWO[0] + tiny[0])
    upper = BASE * (k * LOG_TWO[1] + tiny[1])
    return lower.numerator // lower.denominator, ceil_ratio(upper.numerator, upper.denominator)


@cache
def ratio(part, whole):
    if part == whole:
        return ONE
    assert 1 <= part < whole
    a, b = log_bounds(part)
    c, e = log_bounds(whole)
    return BASE * a // e, ceil_ratio(BASE * b, c)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def mul(x, y):
    return x[0] * y[0] // BASE, ceil_ratio(x[1] * y[1], BASE)


def whole_orders(m, d, unseen, already_inert):
    """Sum complete permutations. The final unspent factors are integrated too."""
    total = old = early = ZERO
    for order in permutations(unseen):
        mass = ONE
        a, n_inert = d, already_inert
        affordable = True
        hit = early_hit = False
        for index, p in enumerate(order):
            mass = mul(mass, ratio(p, m // a))
            a *= p
            affordable = affordable and a <= CUT
            if p % 3 == 2:
                n_inert += 1
                if affordable and n_inert >= 2:
                    hit = True
                if index == 0 and not already_inert and affordable and d * p * p <= m:
                    early_hit = True
        assert a == m
        total = add(total, mass)
        if hit:
            old = add(old, mass)
        if hit or early_hit:
            early = add(early, mass)
    assert total[0] <= BASE <= total[1]
    return old, early


def immediate(m, d, unseen, already_inert):
    inert = [p for p in unseen if p % 3 == 2]
    probability = ZERO
    if already_inert:
        for p in inert:
            if d * p <= CUT:
                probability = add(probability, ratio(p, m // d))
    else:
        for r, s in permutations(inert, 2):
            if d * r * s <= CUT:
                probability = add(probability, mul(ratio(r, m // d), ratio(s, m // d)))
    return probability


def refunds(m, labels):
    sums = [ZERO, ZERO, ZERO, ZERO]
    for size in range(1, len(labels)):
        for origin in combinations(labels, size):
            d = prod(origin)
            if d > CUT or d * d >= m:
                continue
            inside = [p for p in origin if p % 3 == 2]
            if len(inside) > 1:
                continue
            unseen = [p for p in labels if p not in origin]
            if not any(p % 3 == 2 and d * p <= CUT for p in unseen):
                continue
            weight = ratio(inside[0], m) if inside else ratio(m // d, m)
            direct = immediate(m, d, unseen, len(inside))
            old, early = whole_orders(m, d, unseen, len(inside))
            for i, probability in enumerate((direct, old, early)):
                sums[i] = add(sums[i], mul(weight, probability))
            if len(origin) == 1:
                self_mass = mul(weight, ratio(origin[0], m))
                sums[3] = add(sums[3], mul(self_mass, old))
    return sums


def right_rows():
    assert TARGET % 30 == 4 and TARGET % 7 not in (2, 4)
    primes = primes_through(isqrt(HIGH + 8))
    for w in wheel_centers(353):
        q = w - 6
        if q <= LOW:
            continue
        u, p = (w + 2) // 5, TARGET - q
        labels = [factor(v, primes) for v in (p, p + 2, q, q + 2, w, w + 2)]
        if len(labels[0]) != 1 or len(labels[1]) > 2 or len(labels[2]) != 1 or len(labels[3]) > 2:
            continue
        joined = [prime for group in labels for prime in group]
        if len(joined) != len(set(joined)):
            continue
        yield q, u, w, factor(u, primes), labels[4]


def five_inert_examples():
    primes = primes_through(isqrt(4 * 10**9 + 8))
    old = []
    for residue in (353, 653):
        for w in wheel_centers(residue):
            for m in (w, (w + 2) // 5):
                fs = factor(m, primes)
                if len(fs) == len(set(fs)) == 5 and all(p % 3 == 2 for p in fs):
                    pair = fs[-2] * fs[-1]
                    assert pair > CUT and pair * pair > m
                    old.append((m, pair))
    assert sorted(old) == [(85_490_603, 9727), (86_893_103, 20203)]

    for x, branch, n, q, axis, expected in (
        (10**9, "A", 1_500_000_058, 856_676_747, "u", (11, 41, 47, 59, 137)),
        (10**9, "A", 1_500_000_064, 856_167_197, "w", (23, 29, 71, 101, 179)),
        (2 * 10**9, "B", 3_000_000_412, 1_678_291_253, "u", (17, 23, 71, 107, 113)),
        (2 * 10**9, "B", 3_000_000_022, 1_725_271_103, "w", (29, 41, 71, 107, 191)),
    ):
        assert x + x // 2 < n <= 2*x
        if branch == "A":
            assert n % 30 in (4, 16, 28) and q % 1050 == (647 if n % 7 in (2, 4) else 347)
            w, bi = q + 6, 2
        else:
            assert n % 30 in (10, 22) and q % 1050 == (653 if n % 7 in (1, 3) else 353)
            w, bi = q, 4
        u, p = (w + 2) // 5, n - q
        assert 5*x // 6 < w-6 < w <= 7*x // 8 and w == 5*u - 2
        fs = [factor(m, primes) for m in (p, p+2, q, q+2, q+6, q+8)]
        assert len(fs[0]) == len(fs[bi]) == 1 and len(fs[1]) <= 2 and len(fs[bi+1]) <= 2
        joined = [prime for group in fs for prime in group]
        assert len(joined) == len(set(joined))
        m = u if axis == "u" else w
        assert factor(m, primes) == expected and all(v % 3 == 2 for v in expected)
        pair = expected[-2] * expected[-1]
        assert pair * pair < m and pair**100 <= x**49
        half_counts = [sum(prod(g)**2 < m for g in combinations(expected, j)) for j in range(6)]
        assert half_counts == [1, 5, 10, 0, 0, 0]
        print("five-inert original row", x, branch, n, q, axis, m, expected, "largest pair", pair)


def reverse_angle_bound():
    log850, log811 = log_bounds(850), log_bounds(811)
    log4943, log40 = log_bounds(4943), log_bounds(40)
    upper = Fraction(3, 4) + Fraction(log850[1] - log811[0], 4 * (log4943[0] - log40[1]))
    assert upper < Fraction(301, 400)
    print("rank-three residual angular ratio below", upper, "< 301/400")

    # Main Astra's full layer: r is the smallest, h=2, c_-=.0033, c_+=.0037.
    n, c, split, theta = 30_000, 99, 111, 14_700
    cuts = sorted({c, split, theta // 2, n // 3, *range(c + 6, n // 3, 6)})
    original_lo = original_hi = remainder_lo = remainder_hi = 0
    for left, right in zip(cuts, cuts[1:]):
        def ordered_log(x):
            a = max(x, split)
            num, den = log_bounds(n - x - a), log_bounds(a)
            return num[0] - den[1], num[1] - den[0]

        o_lo, o_hi = max(0, ordered_log(right)[0]), ordered_log(left)[1]
        step = right - left
        original_lo += step * o_lo // (n - left)
        original_hi += ceil_ratio(step * o_hi, n - right)
        if right <= theta // 2:
            top = log_bounds(n - theta)
            b_lo = top[0] - log_bounds(theta - left)[1]
            b_hi = top[1] - log_bounds(theta - right)[0]
            remainder_lo += step * (3 * o_lo + b_lo) // (4 * (n - left))
            remainder_hi += ceil_ratio(step * (3 * o_hi + b_hi), 4 * (n - right))
        else:
            remainder_lo += step * o_lo // (n - left)
            remainder_hi += ceil_ratio(step * o_hi, n - right)
    root_hi = Fraction(349572, 10**8)
    assert root_hi**2 >= Fraction(c*split, n*n)
    weak = (Fraction(17_810_724_185, 10**10) * root_hi /
            (Fraction(49998, 200000) - Fraction(92, 1000) - Fraction(c+split, 2*n)))
    fee = weak * Fraction(remainder_hi, BASE)
    fee_hi = ceil_ratio(fee.numerator * BASE, fee.denominator)
    print("full sorted rank-three angles (original, residual):",
          (original_lo, original_hi), (remainder_lo, remainder_hi), "remaining cost upper", fee_hi)


def main():
    sums = [ZERO, ZERO, ZERO, ZERO]
    triples = ZERO
    counts = Counter()
    example = None
    for q, u, w, uf, wf in right_rows():
        counts["candidates"] += 1
        counts["both_prime"] += int(len(uf) == len(wf) == 1)
        for name, m, labels in (("u", u, uf), ("w", w, wf)):
            direct, continued, early, self_return = refunds(m, labels)
            for i, result in enumerate((direct, continued, early, self_return)):
                sums[i] = add(sums[i], result)
            if q == 84_594_647 and name == "w":
                assert m % (11 * 13 * 29) == 0 and continued[0] > direct[1]
                counts["continuation_witness"] += 1
            inert = [r for r in labels if r % 3 == 2]
            if len(inert) != 1 or len(labels) != 3:
                continue
            counts["false_triple_centers"] += 1
            r = inert[0]
            split = [s for s in labels if s != r]
            active = [s for s in split if s*s < m and r*s <= CUT and s*r*r <= m]
            assert len(active) <= 1 and continued == ZERO
            if active:
                expected = ratio(r, m)
                assert early[0] <= expected[1] and expected[0] <= early[1]
                counts[name + "_paid_triples"] += 1
                triples = add(triples, expected)
                if example is None:
                    example = q, name, m, r, active[0], m // (r * active[0])
            else:
                assert early == ZERO
    direct, continued, early, self_return = sums
    assert counts["candidates"] == 129 and counts["both_prime"] == 12
    assert counts["continuation_witness"] == 1
    assert Fraction(direct[1], BASE) < Fraction(5_403_552_501, 2_147_483_648)
    assert Fraction(continued[0], BASE) > Fraction(42_530_929, 16_777_216)
    assert early[0] > continued[1] > direct[1]
    assert (counts["false_triple_centers"], counts["u_paid_triples"], counts["w_paid_triples"]) == (46, 13, 8)
    print("interval unit", BASE, "direct", direct, "continued", continued,
          "first-draw option", early, "self-return V", self_return)
    print("false triples contribution", triples, "counts", dict(counts), "example", example)
    five_inert_examples()
    reverse_angle_bound()


if __name__ == "__main__":
    main()
