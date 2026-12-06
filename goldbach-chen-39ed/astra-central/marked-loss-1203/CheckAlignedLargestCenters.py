"""Outward smooth-center debits and exact checks for aligned quadratic characters."""

from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb, factorial, floor, gcd, isqrt, prod
from pathlib import Path
import json

import CheckCoupledCenterPrefixes as previous
from CheckPhysicalJointLambda2 import factors, primes_up_to


HERE = Path(__file__).resolve().parent
CORE = HERE.parent / "right-core-1203"
C = Q(".0045")
SCALE = 10**14
GRID = 4000
BASE = Q(237669962034680, 10**18)


def cell_mass(index, bound):
    lo = max(C, Q(index, GRID))
    hi = min(bound, Q(index+1, GRID))
    if hi <= lo:
        return 0
    return ceil(SCALE * previous.ratio_log_upper(hi/lo))


def smooth_debit(cutoff):
    # For z in either original center window log(z) > .9998 log X eventually.
    bound = cutoff / Q(".9998")
    masses = [cell_mass(i, bound) for i in range(ceil(bound*GRID))]
    width = (max(1, sum(masses))**11).bit_length()//8 + 1
    packed = previous.pack(masses, width)
    keep = (1 << (8*width*(GRID+1))) - 1
    power = 1
    upper = []
    for j in range(1, 12):
        power = (power*packed) & keep
        # j displayed variables have lower-index sum i, their total is in
        # [i/G,(i+j)/G]. The omitted variable is 1 minus that total.
        start = max(0, ceil((1-bound)*GRID)-j)
        end = min(GRID, floor((1-C)*GRID))
        data = power.to_bytes((GRID+1)*width, "little")
        mass = sum(int.from_bytes(data[i*width:(i+1)*width], "little")
                   for i in range(start, end+1))
        upper.append(Q(mass, factorial(j)*SCALE**j))
    # At most .05 per pure-mother unit on each of the two marked centers.
    return sum(upper)/10


def small_divisors(p_factors, cutoff):
    all_divisors = [1]
    for p in p_factors:
        all_divisors.extend(d*p for d in all_divisors.copy())
    return [d for d in all_divisors if d <= cutoff]


def verify_linear_gate():
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    checks = 0
    for count in range(1, 7):
        for factors in combinations(primes, count):
            m, largest = prod(factors), factors[-1]
            # It suffices to check a cutoff at each jump and at the left endpoint.
            cube = 1
            while cube**3 < m:
                cube += 1
            end = isqrt(m)
            if cube > end:
                continue
            divisors = small_divisors(factors, end)
            choices = {cube, *(a for a in divisors if cube <= a <= end)}
            for y in choices:
                signed = sum(1 if a % largest else -1 for a in divisors if a <= y)
                pure = small_divisors(factors[:-1], y)
                frontier = sum(a*largest > y for a in pure)
                assert signed == frontier >= max(1, count-1)
                assert (signed == 1) == (count == 1 or (count == 2 and factors[0] > y))
                checks += 1
    print("integer divisor cutoffs with an aligned largest prime", checks)


def verify_training_and_holdout():
    for short_count in range(12):
        centered = sum(comb(short_count, j)*((2*j-11)**2-11)
                       for j in range(short_count+1))
        assert Q(centered, 2**short_count) == (short_count-10)*(short_count-11)
    data = json.loads((CORE/"ActualCenterSupport.json").read_bytes())
    high = set()
    high_both_large = set()
    covariance = []
    required_patterns = [{}, {}]
    for target in data["targets"]:
        for point in target["rights"]:
            left, right = sorted(point["factor_q"]), sorted(point["factor_q6"])
            r, s = len(left), len(right)
            for factors in (left, right):
                for pattern, prime in zip(required_patterns, (factors[-1], factors[0])):
                    for p in factors:
                        sign = -1 if p == prime else 1
                        assert pattern.setdefault(p, sign) == sign
            extrema = left[0]*left[-1]*right[0]*right[-1]
            assert gcd(prod(left), prod(right)) == 1
            assert (isqrt(extrema)**2 == extrema) == (r == s == 1)
            covariance.append(int(isqrt(extrema)**2 == extrema))
            if min(r, s) >= 10:
                K = r+s-10
                assert K in (10, 11) and (K-10)*(K-11) == 0
                assert (2*0-11)**2 == 121
                high.add((r, s))
                if min(left[-1], right[-1])**6 > data["X"]:
                    high_both_large.add((r, s))
    assert high == {(10, 10), (10, 11), (11, 10)}
    assert high_both_large == high
    print("stored genuine high rows, reused probe 121, independent probe 11", sorted(high))
    print("both largest primes above sixth root in stored high rows", sorted(high_both_large))
    print("stored double prime pairs detected by square of extremal product",
          sum(covariance), "of", len(covariance))
    print("consistent shared CRT sign prescriptions on the finite rows",
          [len(pattern) for pattern in required_patterns])


def verify_all_raw_ranks():
    # Mean over every sign vector of the actual ordered factors of one axis.
    means = {}
    for rank in range(1, 13):
        for j in range(1, 13):
            index = min(rank, j)-1
            signed_sum = sum(1-2*(((mask >> index) ^ (mask >> (rank-1))) & 1)
                             for mask in range(1 << rank))
            means[rank, j] = Q(signed_sum, 1 << rank)
            assert means[rank, j] == int(rank <= j)
    checked = 0
    low, high = Q(1, 2**19), Q(1, 2**18)
    positive_minimum = Q(1)
    for r in range(1, 13):
        for s in range(1, 13):
            if r+s > 21:
                continue
            a, b, c = [means[r, j] for j in (8, 9, 11)]
            ap, bp, cp = [means[s, j] for j in (8, 9, 11)]
            gate = a + ap - b*bp + (b-a)*cp + c*(bp-ap)
            assert gate == int(min(r, s) <= 9 and r+s <= 20)
            lhs, rhs = Q(1, 2**(r-1)), Q(1, 2**(s-1))
            polynomial = (lhs*rhs-low)*(lhs*rhs-high+(lhs-rhs)**2)
            signed = (lhs**3*rhs+lhs*rhs**3-lhs**2*rhs**2
                      +(low-high)*lhs*rhs-low*(lhs**2+rhs**2)+low*high)
            assert signed == polynomial
            assert Q(9, 2**39)*gate <= signed <= gate
            if gate:
                positive_minimum = min(positive_minimum, signed)
            else:
                assert max(Q(1, 2**r), Q(1, 2**s)) <= Q(1, 2**9)
                assert lhs*rhs <= Q(1, 2**18)
            if min(r, s) == 1:
                prefix = max(0, max(r, s)-6)
                number_prime = int(r == 1) + int(s == 1)
                assert (prefix-10)*(prefix-11) >= 20*number_prime+70*(number_prime == 2)
            checked += 1
    assert positive_minimum == Q(9, 2**39)
    print("raw ordered-rank cells; exact signed original P9/total 20 test", checked)
    print("quadratic-solvability rank test, least positive coefficient", positive_minimum)


def two_valuation(value):
    return (value & -value).bit_length()-1


def verify_euler_obstructions():
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    cases = [0, 0, 0]
    checks = 0
    for rank in range(2, 5):
        for group in combinations(primes, rank):
            m = prod(group)
            if m > 7000:
                continue
            valuations = [two_valuation(p-1) for p in group]
            v, e = two_valuation(m-1), min(valuations)
            if v > e:
                witness, case = group, 0
            elif max(valuations) > e:
                witness, case = [group[valuations.index(max(valuations))]], 1
            else:
                witness, case = group[:2], 2
            cases[case] += 1
            for a in range(1, m):
                if gcd(a, m) != 1:
                    continue
                jacobi = prod(legendre(a, p) for p in group)
                passes = pow(a, (m-1)//2, m) == jacobi % m
                if prod(legendre(a, p) for p in witness) == -1:
                    assert not passes
                    checks += 1
                if m % 4 == 3 and passes:
                    signs = tuple(legendre(a, p) for p in group)
                    assert signs in [(1,)*rank, tuple(legendre(-1, p) for p in group)]
    assert min(cases) > 0
    print("Euler--Jacobi witness types and certified failing units", cases, checks)


def verify_double_prime_projection():
    coefficients = [Q(1)]
    for h in range(1, 20):
        root = Q(1, 2**h)
        expanded = [Q(0)]*(len(coefficients)+1)
        for j, value in enumerate(coefficients):
            expanded[j] -= root*value/(1-root)
            expanded[j+1] += value/(1-root)
        coefficients = expanded
    mass = sum(abs(value) for value in coefficients)
    assert mass == prod(Q(2**h+1, 2**h-1) for h in range(1, 20))
    assert 8 < mass < 9 and sum(coefficients) == 1
    for raw_total in range(2, 22):
        x = Q(1, 2**(raw_total-2))
        assert sum(c*x**j for j, c in enumerate(coefficients)) == int(raw_total == 2)
        three = (64*x**3-56*x**2+14*x-1)/21
        assert Q(64, 65)*three+Q(1, 65) <= int(raw_total <= 5)
        for degree in (3, 5, 7):
            kernel = prod((x*2**h-1)/(2**h-1) for h in range(1, degree+1))
            if 2 < raw_total <= degree+2:
                assert kernel == 0
            elif raw_total > degree+2:
                assert Q(1, 2**(degree*(degree+1)//2)) <= -kernel
                assert -kernel <= Q(1, prod(2**h-1 for h in range(1, degree+1)))
    assert prod(2**h-1 for h in range(1, 8)) == 78129765
    assert (64*Q(-1, 128)+1)/65 == Q(1, 130)
    for rank in range(1, 13):
        vectors = 1 << rank
        for old_pattern in (0, 1, vectors-1):
            total = sum(int(mask == 0)+int(mask == old_pattern) for mask in range(vectors))
            assert Q(total, vectors) == Q(1, 2**(rank-1))
    print("19-probe projection coefficient norm, outward millionths",
          floor(mass*10**6), ceil(mass*10**6))


def legendre(unit, prime):
    value = pow(unit, (prime-1)//2, prime)
    assert value in (1, prime-1)
    return 1 if value == 1 else -1


def verify_opposite_probes():
    primes = (3, 5, 7, 11, 13, 17, 19)
    checks = 0
    for count in range(1, 5):
        for factors in combinations(primes, count):
            m = prod(factors)
            if m > 5000:
                continue
            squared_units = {a*a % m for a in range(m) if gcd(a, m) == 1}
            accepted = set()
            for distinguished in {factors[0], factors[-1]}:
                # For a composite both extreme patterns cannot give Euler liars,
                # for ANY choice of the odd parts of the multiplicative orders.
                for a in range(1, m):
                    if gcd(a, m) == 1 and pow(a, (m-1)//2, m) == m-1:
                        if all(legendre(a, p) == (-1 if p == distinguished else 1)
                               for p in factors):
                            accepted.add(distinguished)
            assert ({factors[0], factors[-1]} <= accepted) == (count == 1)
            for a in range(1, m):
                if gcd(a, m) != 1:
                    continue
                required = {factors[0], factors[-1]} if count > 1 else set()
                negative = {p for p in factors if legendre(a, p) == -1}
                if negative == required:
                    assert (a in squared_units) == (count == 1)
                    checks += 1
    assert legendre(349, 5) == 1 and legendre(349, 7) == -1
    assert legendre(37, 5) == -1 and legendre(37, 7) == 1
    assert pow(349, 17, 35) == 34 and pow(37, 17, 35) != 34
    print("opposed extreme residues and square-root checks", checks)
    print("one Euler liar at m=35; the opposing prime rejects it", 349, 37)


def verify_existing_physical_windows():
    x = 10**7
    lo, hi = 5*x//6, 7*x//8
    small = primes_up_to(isqrt(2*x+20))
    first_probe, second_probe = 577, 673
    assert first_probe in small and second_probe in small
    # For these physical points v <= .9X, so the smaller factor of composite
    # v is strictly below X^(.49998). The common lower cutoff is X^(.092).
    assert 9**25000*x < 10**25000 and 2**2000 > x**9
    rows = [(16500766, 647, "A", 13, {8625347: (2, 3)}),
            (16500760, 653, "B", 12, {8443703: (1, 1), 8590703: (2, 2)})]
    for n, wheel, arm, expected_bank, expected_interior in rows:
        assert x+x//2 < n <= 2*x and n % 6 == 4
        first_q = lo+1+(wheel-lo-1) % 1050
        interior = {}
        bank = 0
        for q in range(first_q, hi-5, 1050):
            t, p = q+6, n-q
            u, v = ((q+8)//5, q+2) if arm == "A" else ((q+2)//5, q+8)
            if not (lo < 5*u-8 and 5*u-2 <= hi):
                continue
            groups = [factors(m, small) for m in (p, p+2, q, q+2, t, q+8)]
            vf = factors(v, small)
            if len(groups[0]) != 1 or len(groups[1]) > 2 or len(factors(u, small)) != 1:
                continue
            if len(vf) > 2 or (len(vf) == 2 and vf[0]**250 <= x**23):
                continue
            flat = [prime for group in groups for prime in group]
            if len(flat) != len(set(flat)):
                continue
            qf, tf = groups[2], groups[4]
            assert 10*v <= 9*x and max(len(qf), len(tf)) <= 5  # de=1
            bank += 1
            def matching(probe, index):
                return all(pow(probe, (prime-1)//2, prime)
                           == (prime-1 if prime == group[index] else 1)
                           for group in (qf, tf) for prime in group)
            if not (matching(first_probe, -1) and matching(second_probe, 0)):
                continue
            interior[q] = (len(qf), len(tf))
            for m, group in ((q, qf), (t, tf)):
                passes = all(pow(base, (m-1)//2, m) == m-1
                             for base in (first_probe, second_probe))
                assert passes == (len(group) == 1)
            roots = prod(1+legendre(first_probe*second_probe, prime) for prime in qf+tf)
            assert roots == 4*int(interior[q] == (1, 1))
        assert bank == expected_bank and interior == expected_interior
        print("original window, both fixed finite probes", n, bank, interior)


def main():
    for cutoff in (Q(".105"), Q(1, 6)):
        fee = smooth_debit(cutoff)
        base = BASE if cutoff == Q(1, 6) else BASE/2**21
        print("cutoff", cutoff, "fee up / 1e18", ceil(fee*10**18),
              "remaining down / 1e18", floor((base-fee)*10**18))
        assert fee < base
    balanced = previous.ratio_log_upper(Q(511, 489)) / 10
    print("balanced two-axis debit up / 1e18", ceil(balanced*10**18))
    verify_linear_gate()
    verify_training_and_holdout()
    verify_all_raw_ranks()
    verify_double_prime_projection()
    verify_opposite_probes()
    verify_euler_obstructions()
    verify_existing_physical_windows()


if __name__ == "__main__":
    main()
