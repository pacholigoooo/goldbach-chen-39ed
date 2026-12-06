"""Certify the two equal rough cutoffs and test the complete-companion wheels."""

import argparse
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import re
import sys

from CheckChen39AffinePairTest import factors, test_product, trial_factors
from Chen39HigherPrimeCoverSearch import smallest_factors_and_omega


def frozen_parts():
    name = "Task39ed11f55ca954f1bb1e72b3"
    root = Path(__file__).resolve().parents[1]
    source = (root/"goldbach-two-sol-1130"/"lean"/"Conjectures"/"Cuts"/
              f"{name}.lean").read_text(encoding="utf-8-sig")
    theorem = re.search(rf"theorem\s+Conjectures\.Cuts\.{name}\s*:\s*(.*?)\s*:=\s*by",
                        source, re.DOTALL)
    if theorem is None:
        raise ValueError("Frozen declaration not found")
    statement = theorem.group(1)
    failure_set = re.search(r"↑(\{\w+ ∈ Finset\.Icc \((\w+) \+ .*?\})\.card",
                            statement, re.DOTALL)
    if failure_set is None:
        raise ValueError("Frozen exceptional set not found")
    return statement, *failure_set.groups()


def print_frozen_audit():
    statement, set_text, scale = frozen_parts()
    print(f"""import Chen39GapSixMoebius
open Chen39GapSixStock Chen39GapSixMoebius
theorem checkedFrozenScores : {statement} ↔
    powerSaving (fun X => failures X (fun n => 0 < ∑ q ∈ sideSupport n, linearScore q)) := by
  apply Iff.trans ?_ frozen_iff_positive_scores
  symm
  have hs ({scale} : ℕ) : failures {scale} originalHit = {set_text} := by
    unfold failures failuresIn originalHit Chen39RoughWitnessCount.chen
    exact @Finset.filter_congr_decidable _ _ _ _ _
  simp only [powerSaving,hs]
#print axioms checkedFrozenScores""")


def wheel(target):
    if target % 5 in (0, 2):
        return "B", 653 if target % 7 in (1, 3) else 353
    return "A", 647 if target % 7 in (2, 4) else 347


def check_wheels():
    for n in range(4, 1050, 6):
        branch, q = wheel(n)
        p = n + 1050 - q
        forced = q + (2 if branch == "B" else 8)
        free = q + (8 if branch == "B" else 2)
        assert forced // 5 in (71, 131) and forced % 5 == 0
        assert gcd(p*(p+2)*q*(q+6)*free*(forced//5), 210) == 1
        assert gcd(forced, 25) == 5
    print("wheel classes checked:", len(range(4, 1050, 6)))


def check_moebius():
    limit = 1_000_000
    least, omega = smallest_factors_and_omega(limit+8)
    mu = [0]*(limit+9)
    mu[1] = 1
    mask = bytearray(limit+9)
    for m in range(2, len(mu)):
        r = least[m]
        s = m//r
        mu[m] = 0 if s % r == 0 else -mu[s]
        mask[m] = s != r and max(0, s-r)**2 <= r
    counts = Counter()
    scores = bytearray(limit+1)
    for q in range(1, limit+1, 2):
        t = q+6
        pair = omega[q] == omega[t] == 1
        score = -mask[q]*mask[t]*(mu[q]+mu[t])
        assert score == 2*pair
        scores[q] = score
        if mask[q] and mask[t]:
            counts[omega[q], omega[t]] += 1
    assert set(counts) == {(1, 1), (1, 2), (2, 1)}
    for prime in (3, 5, 7, 11):
        assert not mask[prime*prime]

    total = 0
    for n in range(1201):
        signed = literal = 0
        for q in range(n+1):
            p = n-q
            if omega[p] != 1 or max(omega[p+2], omega[q+2], omega[q+8]) > 2:
                continue
            signed += scores[q]
            literal += omega[q] == omega[q+6] == 1
        assert signed == 2*literal
        total += literal
    # Two distinct semiprimes six apart can occur with all real side conditions.
    p, q = 197, 209
    assert (p+q) % 6 == 4 and omega[p] == 1
    assert max(omega[p+2], omega[q+2], omega[q+8]) <= 2
    assert mu[q] == mu[q+6] == 1 and not (mask[q] and mask[q+6])
    print("joint-mask orders through 1,000,000:", sorted(counts.items()))
    print("literal ordered representations across all n=0..1200:", total)


def check_window():
    x = 1_000_000
    least, omega = smallest_factors_and_omega(2*x + 10)
    stock_by_wheel = {}
    lower, upper = 5*x//6, 7*x//8
    for branch, residue in (("A", 347), ("A", 647), ("B", 353), ("B", 653)):
        fixed = []
        first = lower+1+(residue-lower-1) % 1050
        for q in range(first, upper+1, 1050):
            u = (q+(2 if branch == "B" else 8))//5
            if not lower < 5*u-8 or not 5*u-2 <= upper:
                continue
            free = q+(8 if branch == "B" else 2)
            if least[u] != u or omega[free] > 2:
                continue
            # This finite sample uses exactly the c=.0045, a=.092, beta=.49998 row.
            if omega[free] == 2 and not (
                    least[free]**250 > x**23 and least[free]**50000 < x**24999):
                continue
            if min(least[q], least[q+6])**2000 <= x**9:
                continue
            if max(omega[q], omega[q+6]) > 12 or omega[q]+omega[q+6] > 21:
                continue
            labels = [r for v in (q, q+2, q+6, q+8) for r in factors(v, least)]
            if len(labels) != len(set(labels)):
                continue
            ordered = sorted(factors(q, least) + factors(q+6, least))
            assert ordered == trial_factors(q*(q+6))
            assert omega[q+2] <= 2 and omega[q+8] <= 2
            # Choose the largest admissible integer K separately at each finite point.
            k = isqrt((ordered[0]-1)//2)
            assert k >= 1 and 2*k*k < ordered[0]
            hit = test_product(q, q+6, ordered, k)
            assert hit == (omega[q] == omega[q+6] == 1)
            fixed.append((q, set(labels), hit))
        stock_by_wheel[branch, residue] = fixed
    all_rows = []
    for row in (4, 10, 16, 22, 28):
        count = Counter()
        for n in range(1_650_000+row, 1_710_000, 30):
            literal = tested = 0
            for q, labels, hit in stock_by_wheel[wheel(n)]:
                p = n-q
                if omega[p] != 1 or omega[p+2] > 2:
                    continue
                left = factors(p, least) + factors(p+2, least)
                if len(left) != len(set(left)) or not labels.isdisjoint(left):
                    continue
                count["ready"] += 1
                tested += hit
                literal += (omega[q] == omega[q+6] == 1 and
                            omega[q+2] <= 2 and omega[q+8] <= 2)
            assert literal == tested
            count["hits"] += int(literal > 0)
            count["witnesses"] += literal
        all_rows.append(count)
        print("row", row, dict(count))
    assert all(c["ready"] > c["witnesses"] > 0 for c in all_rows)


def rough_certificate(c, a, mark_cut, grid, type_ii):
    root = Path(__file__).resolve().parents[1]/"goldbach-chen-39ed"/"astra-central"
    sys.path.insert(0, str(root/"evening-1202"))
    from MixedBuchstabCertificate import UNIT, certify
    from Chen39InteriorExcisionCertificate import (
        TIGHT_EULER_HI, check_tight_euler, concave_weighted_integral, log_interval)

    check_tight_euler()
    q = Fraction
    level = q(24999, 50000)
    assert all((cut*grid).denominator == 1 for cut in (a, c, mark_cut))
    assert 0 < c < a < mark_cut < q(1, 3) and 4*mark_cut > 1
    upper, lower = certify(c, grid, level, a)
    base = q(int(lower[int(level*grid)]), UNIT)
    mark = q(0)
    for j in range(int(a*grid), int(mark_cut*grid)):
        index = (level*grid).__floor__() - j - 1
        mark += q(int(upper[index]), 2*UNIT)*log_interval(q(j+1, j), terms=4)[1]
    one = concave_weighted_integral(
        lambda x: log_interval((1-x-mark_cut)/mark_cut)[1],
        lambda x: -1/(1-x-mark_cut), a, mark_cut, 2048)
    none = concave_weighted_integral(
        lambda x: log_interval((1-2*x)/x)[1],
        lambda x: -2/(1-2*x)-1/x, mark_cut, q(1, 3), 512)
    coefficient = TIGHT_EULER_HI*a/(level-4*c)
    four = max(q(0), 1-a-3*mark_cut)**3/(36*a*mark_cut**3)
    switch = coefficient*(one+2*none+four)
    gain = q(0)
    if type_ii:
        from Chen39TripleSwitchLayers import savings
        endpoint, triple = savings(a,c,level,q(1,2),composite=True,
                                  mark_cut=mark_cut,continuous=True,retuned=True)
        assert endpoint == 0
        gain = triple
    net = base-mark-switch+gain
    scale = 10**12
    print("a, c, mark cutoff, grid:", a, c, mark_cut, grid, flush=True)
    print("integer units 1e-12; base down, mark up, switch up, gain down, net down:",
          (base*scale).__floor__(), (mark*scale).__ceil__(), (switch*scale).__ceil__(),
          (gain*scale).__floor__(), (net*scale).__floor__(), flush=True)
    return net


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--certificate", action="store_true")
    mode.add_argument("--print-frozen-audit", action="store_true")
    cli.add_argument("--type-ii", action="store_true")
    cli.add_argument("--a", type=Fraction, default=Fraction(".092"))
    cli.add_argument("--c", type=Fraction, default=Fraction(".006"))
    cli.add_argument("--mark-cut", type=Fraction, default=Fraction(".299"))
    cli.add_argument("--grid", type=int, default=10000)
    cli.add_argument("--minimum", type=Fraction)
    args = cli.parse_args()
    if args.print_frozen_audit:
        print_frozen_audit()
    elif args.certificate:
        net = rough_certificate(args.c, args.a, args.mark_cut, args.grid, args.type_ii)
        if args.minimum is not None:
            assert net > args.minimum
    else:
        check_wheels()
        check_moebius()
        check_window()
