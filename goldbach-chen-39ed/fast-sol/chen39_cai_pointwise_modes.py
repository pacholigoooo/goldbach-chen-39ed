"""Finite pointwise certificate for the repaired Cai Lemma 6 in 39ed.

The exhaustive part uses factor-order modes, not a mesh of logarithms.
An optional exact integer evaluator below checks selected physical rows.
"""

from dataclasses import dataclass
from fractions import Fraction as Fr
from itertools import combinations, combinations_with_replacement, product
from math import gcd, isqrt, prod


A = Fr(1, 13)
B = Fr(5, 42)
D = Fr(100, 381)
C = Fr(200, 629)
E_MAX = Fr(19, 40) - 2 * A
CUTS = (A, B, D, C)

LT, EQ, GT = -1, 0, 1
SIDES = (LT, EQ, GT)
FIRST_PAIR = (0, 1)
FIRST_TRIPLE = (0, 1, 2)


def compare(x, y):
    return (x > y) - (x < y)


def power_compare(t, x, exponent):
    """Compare integer t to x**exponent without calculating the real power."""
    if exponent < 0:
        return GT
    return compare(t ** exponent.denominator, x ** exponent.numerator)


def at_or_below(side):
    return side in (LT, EQ)


def passes_root(side):
    return side in (EQ, GT)


def is_prime(t):
    return t >= 2 and all(t % p for p in range(2, isqrt(t) + 1))


def mid_pair(tags, pair):
    i, j = pair
    return tags[i] == 1 and tags[j] >= 2


@dataclass(frozen=True)
class Mode:
    tags: tuple
    prefixes: tuple
    first_cube: int | None
    extra_outer: tuple


@dataclass(frozen=True)
class Basic:
    s_lo: int
    s_hi: int
    ones: set
    cross: set
    both: set
    triples: set

    def score(self, shifted_tail):
        return (2 * self.s_lo - len(self.ones) - len(self.cross) - 2 * len(self.both)
                + len(self.triples) - shifted_tail * (self.s_lo + self.s_hi))


def basic_lemma5(tags, low_group, high_group):
    s_lo = int(tags[0] >= low_group)
    s_hi = int(tags[0] >= high_group)
    ones = {i for i, t in enumerate(tags) if s_lo and t < high_group}
    cross = set()
    both = set()
    # For two factors this cap is impossible in J+2. For at least three
    # factors the cap on the actual first two factors is strict.
    if len(tags) >= 3 and s_lo and tags[1] >= high_group:
        (both if s_hi else cross).add(FIRST_PAIR)
    triples = {(0, 1, j) for j in range(2, len(tags)) if s_lo and tags[j] < high_group}
    return Basic(s_lo, s_hi, ones, cross, both, triples)


def corrected_s8(mode, original_cross):
    """(3.8)-(3.11), with the cube equality in the upper branch."""
    tags = mode.tags
    actual_cross = {FIRST_PAIR} if len(tags) >= 3 and mid_pair(tags, FIRST_PAIR) else set()
    assert actual_cross == original_cross
    assert (mode.first_cube is None) == (not actual_cross)

    low_before = actual_cross if mode.first_cube == LT else set()
    high_before = actual_cross - low_before
    assert low_before.isdisjoint(high_before) and low_before | high_before == actual_cross

    low_after = set()
    high_after = {pair for pair, side in mode.extra_outer if at_or_below(side)}
    third = set()
    if len(tags) == 3:
        # For a three-factor row every outer-qualified pair passes the
        # corrected residual test. A nonminimal pair has a strict high cube.
        (low_after if low_before else high_after).update(actual_cross)
    elif low_before:
        assert tags[2] == 2
        third.add(FIRST_TRIPLE)
    else:
        assert not high_before

    projected = {tag[:2] for tag in third}
    assert len(projected) == len(third)
    assert low_after.isdisjoint(projected)
    assert low_before == low_after | projected                   # corrected (3.9)
    assert high_before <= high_after                             # (3.10)
    assert low_after.isdisjoint(high_after)
    survivors = low_after | high_after
    assert len(actual_cross) <= len(survivors) + len(third)       # corrected (3.11)
    return survivors, third


def verify_mode(mode):
    tags = mode.tags
    low = tuple(i for i, t in enumerate(tags) if t == 0)
    mid = tuple(i for i, t in enumerate(tags) if t == 1)
    assert len(mid) == len(mode.prefixes)

    first = basic_lemma5(tags, 0, 3)
    second = basic_lemma5(tags, 1, 2)
    s_a, s_b = first.s_lo, second.s_lo
    s_c, s_d = first.s_hi, second.s_hi
    s3 = set(combinations(low, 2))
    s4 = set()
    small_triples = {(0, i, j) for i, j in combinations(low[1:], 2)}
    capped_triples = set()
    s11 = {(0, 1, i, j) for i, j in combinations(low[2:], 2)}
    s12_exact = set()
    s12_wider = set()

    assert s_b == s_a - len(low) + len(s3) - len(small_triples)   # (3.6)
    for j, k in zip(mid, mode.prefixes):
        assert 0 <= k <= len(low)
        pairs = {(i, j) for i in low[:k]}
        triples = {(0, i, j) for i in low[1:k]}
        s4.update(pairs)
        capped_triples.update(triples)
        s12_exact.update((0, 1, i, j) for i in low[2:k])
        if k >= 2:
            s12_wider.update((0, 1, i, j) for i in low[2:])
        rhs = 1 - len(pairs) + len(triples)
        assert rhs == int(k == 0)
        assert s_b <= rhs                                        # (3.7) for this mark

    assert second.ones == (set(mid) if s_b else set())
    assert len(second.ones) <= len(mid) - len(s4) + len(capped_triples)
    assert s12_exact <= s12_wider

    s8, residual_triples = corrected_s8(mode, second.cross)
    # The three kinds have disjoint positive-triple images when no fourth
    # label is needed. The two other images are respectively S11 and S12.
    used = set()
    negative_triples = ((0, small_triples), (1, capped_triples), (2, residual_triples))
    for kind, family in negative_triples:
        for i, j, k in family:
            if kind == 2 or j == 1:
                target = (i, j, k)
                assert target in first.triples
                exit_label = ("positive triple", target)
            else:
                assert i == 0 and 1 < j < k
                target = (i, 1, j, k)
                if kind == 0:
                    assert target in s11
                    exit_label = ("S11", target)
                else:
                    assert target in s12_exact
                    exit_label = ("S12", target)
            assert exit_label not in used
            used.add(exit_label)
    triple_difference = (len(first.triples) - len(small_triples) - len(capped_triples)
                         - len(residual_triples))
    assert triple_difference >= -len(s11) - len(s12_exact)        # corrected (3.12)

    largest_score = None
    for shifted_tail in (0, 1):
        good = int(len(tags) <= 2 and not shifted_tail)
        sum5 = first.score(shifted_tail) + second.score(shifted_tail)
        assert first.score(shifted_tail) <= 2 * good
        assert second.score(shifted_tail) <= 2 * good
        sigma = shifted_tail * (s_a + s_b + s_c + s_d)

        common = (3 * s_a + s_b + len(s3) - len(first.ones) - len(first.cross)
                  - 2 * len(first.both) - 2 * len(second.both) - sigma)
        after_36 = (common - len(low) - len(second.ones) - len(second.cross)
                    + len(first.triples) - len(small_triples))
        assert after_36 == sum5 - len(second.triples)
        after_37 = (common - len(low) - len(mid) + len(s4) - len(second.cross)
                    + len(first.triples) - len(small_triples) - len(capped_triples))
        assert after_37 <= after_36
        base = common - len(low) - len(mid) + len(s4) - len(s8)
        after_311 = base + triple_difference
        assert after_311 <= after_37
        narrow = base - len(s11) - len(s12_exact)
        wide = base - len(s11) - len(s12_wider)
        assert wide <= narrow <= after_311 <= sum5 <= 4 * good
        if not shifted_tail:
            largest_score = wide
    return largest_score, s8


def finite_modes():
    for n in range(1, 13):
        for small in range(n + 1):
            for middle in range(n - small + 1):
                for high in range(n - small - middle + 1):
                    large = n - small - middle - high
                    tags = (0,) * small + (1,) * middle + (2,) * high + (3,) * large
                    has_first_cross = n >= 3 and mid_pair(tags, FIRST_PAIR)
                    if has_first_cross and n >= 4 and tags[2] >= 3:
                        # Then r3 < sqrt(X/(r1 r2)) < X^c and r3 >= X^c.
                        continue
                    cube_choices = (SIDES if n == 3 else (LT,)) if has_first_cross else (None,)
                    extra_pairs = (() if n != 3 else tuple(
                        pair for pair in combinations(range(n), 2)
                        if pair != FIRST_PAIR and mid_pair(tags, pair)))
                    for ascending in combinations_with_replacement(range(small + 1), middle):
                        prefixes = tuple(reversed(ascending))
                        for side in cube_choices:
                            for extra in product(SIDES, repeat=len(extra_pairs)):
                                yield Mode(tags, prefixes, side, tuple(zip(extra_pairs, extra)))


def exact_mode(x, factors, epsilon=Fr(1, 10**11)):
    """Project an exact physical factor list into the model and check S8 literally."""
    assert x >= 480 and 1 <= len(factors) <= 12
    assert tuple(sorted(set(factors))) == factors
    m = prod(factors)
    q = m - 2
    assert 6 * q > 5 * x and 8 * q <= 7 * x and q + 6 < x
    assert m**3 > x**2 and 2 * m > x
    assert all(is_prime(r) and power_compare(r, x, A) != LT for r in factors)
    tags = tuple(sum(power_compare(r, x, cut) != LT for cut in CUTS) - 1 for r in factors)
    low_factors = [r for r, group in zip(factors, tags) if group == 0]
    middle_factors = [r for r, group in zip(factors, tags) if group == 1]
    prefixes = tuple(sum(at_or_below(power_compare(r * s, x, E_MAX - epsilon)) for r in low_factors)
                     for s in middle_factors)
    assert all(left >= right for left, right in zip(prefixes, prefixes[1:]))
    has_first_cross = len(factors) >= 3 and mid_pair(tags, FIRST_PAIR)
    cube = compare(factors[0] * factors[1]**3, x) if has_first_cross else None
    extra = tuple((pair, compare(factors[pair[0]] * factors[pair[1]]**2, x))
                  for pair in combinations(range(len(factors)), 2)
                  if len(factors) == 3 and pair != FIRST_PAIR and mid_pair(tags, pair))
    mode = Mode(tags, prefixes, cube, extra)
    _, model_s8 = verify_mode(mode)
    repaired, printed = set(), set()
    for i, j in combinations(range(len(factors)), 2):
        if not mid_pair(tags, (i, j)) or factors[i] * factors[j]**2 > x:
            continue
        scale = factors[i] * factors[j]
        if all(passes_root(compare(scale * r**2, x)) for k, r in enumerate(factors) if k not in (i, j)):
            repaired.add((i, j))
        if all(passes_root(compare(scale * r**2, x)) for k, r in enumerate(factors) if k != i):
            printed.add((i, j))
    assert model_s8 == repaired
    return mode, repaired, printed


def run_exact_checks():
    assert 0 < A < B < D < C < Fr(1, 3)
    assert E_MAX - A < D and (1 - B - D) / 2 < C and A + 3*C > 1 and 4*D > 1
    assert at_or_below(EQ) and passes_root(EQ)
    assert (not passes_root(LT)) and (not at_or_below(GT))
    assert power_compare(2, 2**13, A) == EQ

    x = 10**8
    factors = (11, 131, 58789)
    q = prod(factors) - 2
    n = 180000034

    assert all(is_prime(t) for t in (*factors, q, q + 6, n - q))
    assert x + x//2 < n <= 2*x
    assert n % 6 == n % 5 == 4 and q % 150 == 47
    assert all(gcd(t, 210) == 1 for t in (q, q + 2, q + 6, (q + 8)//5, n - q, n - q + 2))
    mode, repaired, printed = exact_mode(x, factors)
    assert mode.first_cube == LT and repaired == {FIRST_PAIR} and not printed
    fixed_score, _ = verify_mode(mode)
    assert fixed_score == 0 and fixed_score + len(repaired) - len(printed) == 1

    outer_equal, survivors, _ = exact_mode(11 * 199**2, (11, 173, 199))
    assert ((0, 2), EQ) in outer_equal.extra_outer and (0, 2) in survivors
    cube_equal, survivors, _ = exact_mode(5 * 31**3, (5, 31, 821))
    assert cube_equal.first_cube == EQ and FIRST_PAIR in survivors


def main():
    if not __debug__:
        raise RuntimeError("Run this certificate with assertion checking enabled.")
    run_exact_checks()
    modes = cube_equals = outer_equals = 0
    for mode in finite_modes():
        verify_mode(mode)
        modes += 1
        cube_equals += int(mode.first_cube == EQ)
        outer_equals += sum(side == EQ for _, side in mode.extra_outer)
    print(f"Verified {modes} factor-order modes and {2 * modes} arbitrary tail-flag cases.")
    print(f"Included {cube_equals} cubic equalities and {outer_equals} nonminimal outer-cap equalities.")
    print("Exact physical examples verify the printed S8 counterexample and both repaired dynamic ties.")


if __name__ == "__main__":
    main()

