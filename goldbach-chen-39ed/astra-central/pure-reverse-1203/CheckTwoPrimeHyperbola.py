"""Two-prime cutoff identities and outward coefficients on the original E1."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import factorial, fsum, gcd, isqrt, log, prod

from CheckCentralInterior import factors, prime_table
from CheckFees import SCALE, ceil_scaled, floor_scaled, log_bounds, show
from CheckShortDivisorMoment import boxes, exp_upper


def euler_factor():
    harmonic = sum(Q(1, k) for k in range(1, 129))
    log_lo, log_hi = log_bounds(Q(128))
    gamma_lo = harmonic-log_hi-Q(1, 256)
    gamma_hi = harmonic-log_lo-Q(1, 256)+Q(1, 12*128**2)
    x = 3*gamma_lo
    exp_lo = sum(x**k/factorial(k) for k in range(33))
    return 1/exp_upper(3*gamma_hi), 1/exp_lo


@lru_cache(maxsize=None)
def angular_integrals(a, b):
    e = log_bounds(Q(b, a))
    theta = log_bounds(Q(500-a, 500-b))
    upper_form = log_bounds(Q(1000-b, 1000-a))
    change_in_reciprocal = Q(2000, 500-b)-Q(2000, 500-a)
    return tuple((3*e[i]+6*theta[i]+upper_form[i],
                  Q(9, 4)*e[i]+2*theta[i]+change_in_reciprocal)
                 for i in (0, 1))


def coefficients():
    lower = [0, 0]
    upper = [0, 0]
    count = cells = 0
    for h, k, a, b in boxes(True):
        v = 1000-h-k
        assert v-2 > k+1 > h+1
        low, high = angular_integrals(a, b)
        for j in (0, 1):
            lower[j] += floor_scaled(low[j]*1000/((h+1)*(k+1)*(v-2)))
            upper[j] += ceil_scaled(high[j]*1000/(h*k*v))
        count += 1
        cells += b-a
    assert (count, cells) == (11191, 580310)
    euler_lo, euler_hi = euler_factor()
    for i, (name, multiplier) in enumerate(
            (("boundary coefficient", Q(3, 2)), ("raw even coefficient", Q(1, 4)))):
        lo = Q(lower[i], SCALE)*euler_lo*multiplier
        hi = Q(upper[i], SCALE)*euler_hi*multiplier
        show(name, lo, hi)
        if i == 0:
            assert Q(".97184912") < lo < hi < Q(".97487739")
        else:
            assert Q(".14") < lo < hi
    print(f"E1: {count} original boxes, {cells} unit eta-cells")


@lru_cache(maxsize=256)
def subsets(primes):
    return tuple(s for k in range(len(primes)+1) for s in combinations(primes, k))


def direct(primes, z):
    delta = double = single = residual = 0
    for subset in subsets(primes):
        if prod(subset) < z:
            continue
        mu = (-1)**len(subset)
        delta -= mu
        if len(subset) == 1:
            single += 1
        elif subset[-1]*subset[-2] >= z:
            double += mu
        else:
            assert len(subset) >= 3
            residual -= mu
    return delta, double, single, residual


def complement(primes, z):
    if not primes:
        return 0, 0, 0, 0
    least = primes[0]
    window = [s for s in subsets(primes[1:]) if prod(s) < z <= least*prod(s)]
    boundary = sum(len(s) == 1 for s in window)
    small = sum(len(s) == 0 for s in window)
    rest = sum((-1)**len(s) for s in window if len(s) >= 2)
    double = sum(least*p >= z for p in primes[1:])
    single = sum(p >= z for p in primes)
    assert double-single == boundary-small
    return rest-boundary+small, double, single, rest


def test_factor_sets():
    comparisons = band_checks = 0
    for n in subsets((2, 3, 5, 7, 11, 13)):
        tests = {2, 29, 71, 101, 1001}
        for s in subsets(n):
            value = prod(s)
            tests.update(z for z in (value-1, value, value+1) if z > 1)
        for z in sorted(tests):
            assert direct(n, z) == complement(n, z)
            comparisons += 1
        for band in subsets(n):
            value = sum((-1)**len(s) for s in subsets(n) if len(set(s) & set(band)) >= 2)
            expected = max(0, len(band)-1) if n == band else 0
            assert value == expected
            band_checks += 1
    print(f"factor sets: {comparisons} cutoff identities, {band_checks} two-tag identities")


@lru_cache(maxsize=None)
def grid_index(p, x):
    h = int(1000*log(p)/log(x))
    while p**1000 < x**h:
        h -= 1
    while p**1000 >= x**(h+1):
        h += 1
    return h


def physical_test(x, targets):
    limit = isqrt(7*x//8+20)+1
    small_table = prime_table(limit)
    primes = [p for p in range(2, limit+1) if small_table[p]]
    low_product = 7*11*13*17*19
    by_hk = {}
    for h, k, a, b in boxes(True):
        by_hk.setdefault((h, k), []).append((a, b))
    largest_error = 0.
    rows = []
    all_primes = nonzero = comparisons = nonzero_residual = 0
    for shift, wheel, offset, n in ((2, 19, 6, targets[0]), (8, 1, -6, targets[1])):
        assert x+x//2 < n <= 2*x and n%6 == 4
        assert (n%5 in (1, 3, 4)) == (shift == 2)
        low, high = 5*x//6+shift, 7*x//8+shift
        branch_rows = 0
        for m in range(low+1+(wheel-low-1)%30, high+1, 30):
            u, left = (m+offset)//5, n+shift-m
            full = m*(m-2)*u*(5*u-2)
            if u%5 == 0 or gcd(full*left*(left+2), low_product) != 1:
                continue
            fs = sorted(factors(m, primes))
            if len(fs) != 3 or len(set(fs)) != 3:
                continue
            ranges = by_hk.get((grid_index(fs[0], x), grid_index(fs[1], x)), ())
            if not ranges:
                continue
            for rho in set(factors(m-2, primes)):
                if not any(a <= grid_index(rho, x) < b for a, b in ranges):
                    continue
                forms = ((m-2)//rho, u, 5*u-2)
                slots = [tuple(sorted(factors(f, primes))) for f in forms]
                all_factors = fs+[rho]+[p for slot in slots for p in slot]
                if len(all_factors) != len(set(all_factors)):
                    continue
                branch_rows += 1
                all_primes += int(all(len(slot) == 1 for slot in slots))
                # These integer cutoffs test the endpoint algebra at moderate X.
                # The asymptotic D_rho is defined in the note.
                cutoffs = {71, 1001, 10007}
                smallest_survivors = tuple(sorted(p for slot in slots for p in slot[:-1]))
                if len(smallest_survivors) >= 3:
                    cutoffs.add(prod(smallest_survivors))
                direct_terms = []
                for choice in product(*(subsets(slot) for slot in slots)):
                    d = prod(prod(s) for s in choice)
                    ps = tuple(sorted(p for s in choice for p in s))
                    weight = prod(log(f//prod(s))/log(f) for f, s in zip(forms, choice))
                    direct_terms.append((d, ps, (-1)**len(ps)*weight))
                paired_terms = []
                for anchors in product(*slots):
                    prob = prod(log(p)/log(f) for p, f in zip(anchors, forms))
                    survivors = tuple(sorted(set(all_factors)-set(fs)-{rho}-set(anchors)))
                    paired_terms.append((prob, survivors))
                row_nonzero = has_residual = False
                for z in cutoffs:
                    direct_parts = [[], [], [], []]
                    for d, ps, signed in direct_terms:
                        if d < z:
                            continue
                        direct_parts[0].append(-signed)
                        if len(ps) == 1:
                            direct_parts[2].append(-signed)
                        elif ps[-1]*ps[-2] >= z:
                            direct_parts[1].append(signed)
                        else:
                            direct_parts[3].append(-signed)
                    expected = tuple(map(fsum, direct_parts))
                    paired_parts = [[], [], [], []]
                    for prob, survivors in paired_terms:
                        for j, value in enumerate(complement(survivors, z)):
                            paired_parts[j].append(prob*value)
                    largest_error = max(largest_error, *(abs(a-fsum(b)) for a, b in
                                                          zip(expected, paired_parts)))
                    row_nonzero |= abs(expected[0]) > 1e-12
                    has_residual |= abs(expected[3]) > 1e-12
                    comparisons += 1
                nonzero += row_nonzero
                nonzero_residual += has_residual
        rows.append(branch_rows)
    assert min(rows) > 0 and nonzero > 0 and largest_error < 1e-12
    print(f"physical E1 X={x}: A={rows[0]}, B={rows[1]}, prime triples={all_primes}, "
          f"cutoff cases={comparisons}, nonzero rows={nonzero}, "
          f"nonzero R3 rows={nonzero_residual}, max log-weight error={largest_error:.3g}")
    return nonzero_residual


if __name__ == "__main__":
    coefficients()
    test_factor_sets()
    first = physical_test(4734685, (7102048, 7102030))
    second = physical_test(100000000, (175000006, 175000000))
    assert first+second > 0
