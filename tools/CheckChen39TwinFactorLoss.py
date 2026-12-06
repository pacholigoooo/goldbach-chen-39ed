"""Check the fixed-gap correction, modular lifts and quadratic sieve root counts."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import re

from CheckChen39AffinePairTest import factors, trial_factors
from CheckChen39GapSixStock import frozen_parts, wheel
from Chen39HigherPrimeCoverSearch import smallest_factors_and_omega


def print_frozen_audit():
    statement, failure_set, scale = frozen_parts()
    source = Path(__file__).resolve().parents[1]/"goldbach-chen-39ed"/"Chen39TwinFactorLoss.lean"
    names = re.findall(r"^theorem (\w+)", source.read_text(encoding="utf-8"), re.MULTILINE)
    assert "least_cut_of_gap" in names and "frozen_iff_positive_surplus" in names
    print("import Chen39TwinFactorLoss\nopen Chen39GapSixStock Chen39TwinFactorLoss")
    for name in names:
        print(f"#print axioms Chen39TwinFactorLoss.{name}")
    print(f"""theorem checkedTwinFactorSurplus : {statement} ↔
    powerSaving (fun X => failures X (fun n => countOn n lowerLoss + countOn n upperLoss <
        countOn n (fun q => narrow q ∧ narrow (q+6)))) := by
  apply Iff.trans ?_ frozen_iff_positive_surplus
  symm
  have hs ({scale} : ℕ) : failures {scale} originalHit = {failure_set} := by
    unfold failures failuresIn originalHit Chen39RoughWitnessCount.chen
    exact @Finset.filter_congr_decidable _ _ _ _ _
  simp only [powerSaving,hs]
#print axioms checkedTwinFactorSurplus""")


def check_factor_rectangles():
    checks = 0
    for ell in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        for slope, offset in ((5, -8), (5, -2), (1, -6), (1, 0)):
            counts = Counter((slope*r*s+offset) % ell for r in range(ell) for s in range(ell))
            for n in range(ell):
                forbidden = {x % ell for x in (0, -2, -6, -8, n, n+2)}
                assert offset % ell in forbidden
                actual = sum(v for x, v in counts.items() if x not in forbidden)
                assert actual == (ell-1)*(ell-len(forbidden))
                checks += 1
    print("two-factor local rectangle densities checked:", checks)


def narrow(m, least):
    if m < 2:
        return False
    r = least[m]
    s = m//r
    gap = max(s-r, 0)
    return s != r and gap <= 2 and gap*gap <= r


def refined_wheel(n):
    branch, b = wheel(n)
    chosen = 6 if n % 11 in (1, 10) else 1
    lift = b+1050*((9*(chosen-b)) % 11)
    return branch, lift


def check_period():
    squares = {a*a % 11 for a in range(11)}
    eligible = [q for q in range(11) if q*(q+2)*(q+6)*(q+8) % 11
                and (q+1) % 11 not in squares and (q+7) % 11 not in squares]
    assert eligible == [1, 6]
    for n in range(4, 11550, 6):
        branch, q = refined_wheel(n)
        _, original = wheel(n)
        assert q < 11550 and q % 1050 == original and q % 11 in eligible
        assert (n-q)*(n-q+2) % 11
        u = (q+(2 if branch == "B" else 8))//5
        assert u % 5 == 1 and (u+1) % 5 not in {0, 1, 4}
    print("target classes modulo 11550:", len(range(4, 11550, 6)))


def check_true_seeds():
    seeds = {}
    for b in (347, 647, 353, 653):
        for a in (1, 6):
            residue = b+1050*((9*(a-b)) % 11)
            found = []
            for q in range(residue, 3_118_848, 11550):
                if all(len(trial_factors(t)) == 1 for t in (q, q+6)) and all(
                        len(trial_factors(t)) <= 2 for t in (q+2, q+8)):
                    found.append(q)
                    if len(found) == 8:
                        break
            assert len(found) == 8
            seeds[residue] = found
    assert sorted(s[0] for s in seeds.values()) == [
        347, 353, 5897, 12953, 19553, 357347, 422753, 492047]
    print("genuine seeds:", sum(map(len, seeds.values())), "largest:",
          max(s[-1] for s in seeds.values()))


def check_small_wheel():
    squares = {d: {a*a % d for a in range(d)} for d in (4, 5, 25)}
    seeds = {}
    for n in range(4, 2100, 6):
        branch, q = wheel(n)
        u = (q+(2 if branch == "B" else 8))//5
        assert gcd((n-q)*(n-q+2), 2100) == 1
        for m in (u, q, q+6):
            assert any((m+1) % d not in sq for d, sq in squares.items())
        if q in seeds:
            continue
        hits = []
        for b in range(q, 1_000_000, 2100):
            if all(len(trial_factors(x)) == 1 for x in (b, b+6)) and all(
                    len(trial_factors(x)) <= 2 for x in (b+2, b+8)):
                hits.append(b)
                if len(hits) == 8:
                    break
        assert len(hits) == 8 and hits[0] == q
        seeds[q] = hits
    print("small wheel:", len(range(4, 2100, 6)), "target classes;",
          sum(map(len, seeds.values())), "genuine seeds; largest:",
          max(s[-1] for s in seeds.values()))


def check_quadratic_partition(least, omega):
    bound = 1_000_000
    polynomial = set()
    for r in range(5, isqrt(bound+6)+1, 2):
        if least[r] != r or least[r+2] != r+2:
            continue
        m = r*(r+2)
        for j in (0, 6):
            q = m-j
            if 1 <= q <= bound and omega[q+6-j] == 1:
                polynomial.add((q, j))
    actual = set()
    for q in range(1, bound+1, 2):
        allowed = narrow(q, least)
        passes_square = q == 3 or isqrt(q+1)**2 != q+1
        assert (allowed and passes_square) == (omega[q] == 1)
        if allowed and narrow(q+6, least):
            if omega[q] != 1:
                actual.add((q, 0))
            if omega[q+6] != 1:
                actual.add((q, 6))
    assert actual == polynomial
    assert len({q for q, _ in actual}) == len(actual)
    count = Counter(j for _, j in actual)
    print("quadratic losses before companions through 1,000,000:", sorted(count.items()))
    for start in (0, 3, 24, 119, 2100, 99_900):
        for length in (0, 1, 16, 101, 750):
            for offset in (1, 7):
                direct = sum(isqrt(q+offset)**2 == q+offset
                             for q in range(start+1, start+length+1))
                assert direct == isqrt(start+length+offset)-isqrt(start+offset)

    totals = Counter()
    for n in range(2501):
        hits = unsigned = 0
        for q in range(1, n+1, 2):
            p = n-q
            if omega[p] != 1 or max(omega[p+2], omega[q+2], omega[q+8]) > 2:
                continue
            hits += omega[q] == omega[q+6] == 1
            unsigned += narrow(q, least) and narrow(q+6, least)
        losses = Counter(j for q, j in polynomial if q <= n and omega[n-q] == 1
                         and max(omega[n-q+2], omega[q+2], omega[q+8]) <= 2)
        assert unsigned == hits+losses[0]+losses[6]
        totals.update({"true": hits, "low": losses[0], "high": losses[6]})
    assert min(totals.values()) > 0
    print("full original support n=0..2500:", dict(totals))


def check_roots(least):
    checked = collisions = 0
    for ell in range(31, 198):
        if least[ell] != ell:
            continue
        residues = [a*a % ell for a in range(ell)]
        square_count = Counter(residues)
        for j, fixed in ((0, (1, -5, -1, -7)), (6, (1, 7, 5, -1))):
            for n in range(ell):
                values = {*fixed, n+j+1, n+j+3}
                roots = {v % ell for v in values}
                actual = 0
                for a in range(ell):
                    q = a*a-1-j
                    other = q+6-j
                    if (a-1)*(a+1)*other*(q+2)*(q+8)*(n-q)*(n-q+2) % ell == 0:
                        actual += 1
                assert actual == sum(square_count[b] for b in roots)
                collision = any((n+j+k-v) % ell == 0 for k in (1, 3) for v in fixed)
                assert (len(roots) < 6) == collision
                collisions += collision
                checked += 1
    print("seven-polynomial local cases:", checked, "with collisions:", collisions)


def legendre(a, ell):
    value = pow(a % ell, (ell-1)//2, ell)
    return -1 if value == ell-1 else value


def check_moments():
    primes = (7, 11, 13)
    modulus = prod(primes)
    for shift in (1, 3, 7, 9):
        values = [sum((modulus//p)*legendre(n+shift, p) for p in primes)
                  for n in range(modulus)]
        for k in (1, 2, 3):
            direct = Fraction(sum(v**(2*k) for v in values), modulus**(2*k+1))
            independent = Fraction()
            for choices in product(primes, repeat=2*k):
                repeats = Counter(choices)
                if all(e % 2 == 0 for e in repeats.values()):
                    independent += prod(Fraction(p-1, p**(e+1)) for p, e in repeats.items())
            assert direct == independent
            assert direct <= (2*k*sum(Fraction(1, p*p) for p in primes))**k
    print("complete-period even moments checked:", 12)


def check_incomplete_character_sums():
    primes = (3, 5, 7, 11)
    values = {p: [0 if a == 0 else (1 if pow(a, (p-1)//2, p) == 1 else -1)
                  for a in range(p)] for p in primes}
    checked = 0
    for exponents in product(range(3), repeat=len(primes)):
        odd = [p for p, e in zip(primes, exponents) if e % 2]
        if not odd or sum(exponents) % 2:
            continue
        even = [p for p, e in zip(primes, exponents) if e == 2]
        for start, length, shift in ((0, 9, 1), (11, 96, 7), (121, 201, 3), (701, 79, 9)):
            low, high = start+shift, start+length+shift
            direct = sum(prod(values[p][m % p]**e for p, e in zip(primes, exponents))
                         for m in range(low+1, high+1))
            inclusion = 0
            for flags in product((0, 1), repeat=len(even)):
                d = prod(p for p, bit in zip(even, flags) if bit)
                coefficient = (-1)**sum(flags)*prod(values[p][d % p] for p in odd)
                inclusion += coefficient*sum(prod(values[p][m % p] for p in odd)
                                             for m in range(low//d+1, high//d+1))
            assert inclusion == direct
            checked += 1
    print("incomplete character sums with odd/even prime multiplicities:", checked)


def check_outer_stock(least, omega, modulus, select_wheel):
    target, q = 71500, 39203
    u = (q+2)//5
    assert wheel(target) == ("B", q % 1050)
    assert q % 11550 != refined_wheel(target)[1]
    assert narrow(u, least) and narrow(q, least) and least[q] != q
    x = 1_000_000
    rows = {}
    for res in (4, 10, 16, 22, 28):
        counts = Counter()
        for n in range(1_650_000+res, 1_710_000, 30):
            branch, a = select_wheel(n)
            lo, hi = 5*x//6, 7*x//8
            first = lo+1+(a-lo-1) % modulus
            has_hit = False
            for q in range(first, hi+1, modulus):
                u = (q+(2 if branch == "B" else 8))//5
                if not (lo < 5*u-8 and 5*u-2 <= hi):
                    continue
                b = q if branch == "A" else q+6
                w = 5*u-2
                p = n-q
                if omega[b] != 1 or omega[p] != 1 or max(omega[b+2], omega[p+2]) > 2:
                    continue
                if min(least[u], least[w])**10000 <= x**33 or max(omega[u], omega[w]) > 12:
                    continue
                if omega[b+2] == 2 and not (least[b+2]**200 > x**21
                                            and least[b+2]**2500 < x**1249):
                    continue
                labels = [f for m in (p, p+2, q, q+2, q+6, q+8) for f in factors(m, least)]
                if len(labels) != len(set(labels)):
                    continue
                assert (u+1) % 5 == 2
                if modulus == 11550:
                    assert (w+1) % 11 in (2, 7, 8)
                else:
                    assert modulus == 2100 and w % 4 == 1
                true = omega[q] == omega[q+6] == 1 and max(omega[q+2], omega[q+8]) <= 2
                assert true == (narrow(u, least) and narrow(w, least))
                counts["ready"] += 1
                counts["true"] += true
                has_hit = has_hit or true
            counts["distinct_target_hits"] += has_hit
        assert counts["ready"] > 0 and 0 <= counts["true"] <= counts["ready"]
        rows[res] = dict(counts)
    print("two genuine Chen endpoints, X=1,000,000, modulus", modulus, rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print-frozen-audit", action="store_true")
    if parser.parse_args().print_frozen_audit:
        print_frozen_audit()
        raise SystemExit
    check_period()
    check_true_seeds()
    check_small_wheel()
    check_factor_rectangles()
    least, omega = smallest_factors_and_omega(2_000_010)
    check_quadratic_partition(least, omega)
    check_roots(least)
    check_moments()
    check_incomplete_character_sums()
    check_outer_stock(least, omega, 11550, refined_wheel)
    check_outer_stock(least, omega, 2100, wheel)
