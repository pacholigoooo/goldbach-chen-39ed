"""Outward area bounds and exact finite checks for the joint divisor cutoff."""

from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import exp, factorial, fsum, log, prod

from CheckFees import SCALE, ceil_scaled, floor_scaled, log_bounds, show
from CheckCentralInterior import factors, prime_table


GRID = 1000


def runs(values):
    """Write unit grid cells as disjoint half-open intervals."""
    if not values:
        return
    start = previous = values[0]
    for value in values[1:]:
        if value != previous + 1:
            yield start, previous + 1
            start = value
        previous = value
    yield start, previous + 1


def separated(lo1, hi1, lo2, hi2, gap):
    return hi1 + gap <= lo2 or hi2 + gap <= lo1


def boxes(expanded):
    for h in (range(151, 327) if expanded else range(160, 260)):
        for k in (range(337, 430) if expanded else range(350, 420)):
            if (h, k) == (210, 375):
                continue
            lhigh = GRID-h-k
            llow = lhigh-2
            if expanded:
                if llow < k+3 or not separated(k, k+1, 344, 349, 0):
                    continue
                if not separated(llow, lhigh, 344, 349, 0):
                    continue
                eta = [e for e in range(401, 495)
                       if separated(e, e+1, llow, lhigh, 3)
                       and separated(e, e+1, h+k, h+k+2, 3)]
            else:
                if h+1+2*(k+1) > 990:
                    continue
                eta = list(range(410, 470))
            for e, f in runs(eta):
                yield h, k, e, f


def mass(expanded):
    """Integrate eta exactly up to certified logs; use interval bounds for h,k."""
    lower = upper = count = cells = 0
    for h, k, e, f in boxes(expanded):
        eta_lo, eta_hi = log_bounds(Q(f*(GRID-e), e*(GRID-f)))
        v = GRID-h-k
        lower += floor_scaled(eta_lo*GRID / ((h+1)*(k+1)*v))
        upper += ceil_scaled(eta_hi*GRID / (h*k*(v-2)))
        count += 1
        cells += f-e
    return Q(lower, SCALE), Q(upper, SCALE), count, cells


def exp_upper(x, order=32):
    assert 0 < x < order+2
    partial = sum(x**j/factorial(j) for j in range(order+1))
    first_omitted = x**(order+1)/factorial(order+1)
    return partial + first_omitted/(1-x/(order+2))


def reverse_rough_lower():
    # Block probabilities sum to <3. V_j>=exp(-6) when all p in the block are large.
    bound = exp_upper(Q(6))*Q(3**15, factorial(15))/(1-Q(9, 16*17))
    assert bound < Q('.005')
    harmonic = sum(Q(1, k) for k in range(1, 129))
    euler_upper = harmonic-log_bounds(Q(128))[0]
    assert 3*euler_upper < Q(7, 4) and exp_upper(Q(7, 4)) < 6
    h = log_bounds(Q(153, 151))
    k = log_bounds(Q(340, 338))
    eta = log_bounds(Q(419*589, 411*581))
    tagged = (1-bound)*h[0]*k[0]*eta[0]*5000**3/6
    show('reverse positive block relative loss upper bound', bound, bound)
    assert h[1]*k[1]*eta[1]/Q('.507') < Q('.000006')
    max_labels = max(nr*ns for nr in range(1, 7) for ns in range(1, 3)
                     if 151*nr+338*ns < 1000)
    assert max_labels == 4
    show('reverse rough distinct integer coefficient lower bound', tagged/max_labels, tagged/max_labels)
    assert tagged/max_labels > 13262


def mobius_divisors(n, primes):
    prime_factors = sorted(set(factors(n, primes)))
    terms = [(1, 1)]
    for p in prime_factors:
        terms += [(d*p, -mu) for d, mu in terms]
    return terms


@lru_cache(maxsize=256)
def finite_cutoff(d):
    """Smooth cutoff flat through 31 and zero from 71 in the finite check."""
    if d <= 31:
        return 1.0
    if d >= 71:
        return 0.0
    x = log(d/31)/log(71/31)
    left, right = exp(-1/x), exp(-1/(1-x))
    return right/(left+right)


def physical_identities():
    # log(d)/A is evaluated using an additive integer weight instead, so that
    # full = short + long and the prime cases can be checked as exact rationals.
    x = 4734685
    fine = prime_table(7*x//8+20)
    primes = [p for p in range(2, 2110) if fine[p]]
    candidates = []
    for shift, wheel, offset, n in ((2, 19, 6, 7102048), (8, 1, -6, 7102030)):
        lo, hi = 5*x//6+shift, 7*x//8+shift
        for m in range(lo+1+(wheel-lo-1)%30, hi+1, 30):
            u = (m+offset)//5
            if u%5 == 0 or any((n+shift-m)%p in (0, p-2) for p in (7, 11, 13, 17, 19)):
                continue
            fs = factors(m, primes)
            if len(fs) != 3 or len(set(fs)) != 3:
                continue
            for rho in sorted(set(factors(m-2, primes))):
                if not (rho**100 > x**40 and rho**2 < m-2):
                    continue
                forms = ((m-2)//rho, u, 5*u-2)
                if min(forms) <= 71:
                    continue
                candidates.append((m, rho, forms))
    assert any(m == 4041811 and rho == 647 for m, rho, _ in candidates)
    count_true = count_mixed = count_squarefree = 0
    largest_error = 0.0
    for _, _, forms in candidates:
        # omega_add(d)=sum of prime factors with multiplicity is completely additive.
        def omega_add(d):
            return sum(factors(d, primes))
        weights = [[(d, mu*(1-Q(omega_add(d), omega_add(f))))
                    for d, mu in mobius_divisors(f, primes)] for f in forms]
        sums = [Q(0), Q(0)]
        for item in product(*weights):
            multiple = prod(d for d, _ in item)
            sums[multiple > 71] += prod(coefficient for _, coefficient in item)
        target = prod(Q(1, len(factors(f, primes)))
                      if len(set(factors(f, primes))) == 1 else Q(0) for f in forms)
        assert sum(sums) == target
        # Independent evaluation with the actual logarithms and a smooth cutoff.
        real_terms = [[(d, mu, 1-log(d)/log(f)) for d, mu in mobius_divisors(f, primes)]
                      for f in forms]
        short, even, odd = [], [], []
        for triple in product(*real_terms):
            d = prod(item[0] for item in triple)
            sign = prod(item[1] for item in triple)
            weight = prod(item[2] for item in triple)
            phi = finite_cutoff(d)
            short.append(sign*phi*weight)
            (even if sign == 1 else odd).append((1-phi)*weight)
        actual = fsum(short)+fsum(even)-fsum(odd)
        largest_error = max(largest_error, abs(actual-float(target)))
        if all(len(fs) == len(set(fs)) for fs in (factors(f, primes) for f in forms)):
            count_squarefree += 1
            assert target == int(all(fine[f] for f in forms))
        if all(fine[f] for f in forms):
            assert sums[0] == 1 and sums[1] == 0
            assert fsum(short) == 1 and fsum(even) == fsum(odd) == 0
            count_true += 1
        elif sums[0] != 0:
            count_mixed += 1
    assert count_true > 0 and count_mixed > 0
    assert largest_error < 1e-12
    print(f'finite algebra: {len(candidates)} tagged rows, {count_true} prime triples, '
          f'{count_mixed} non-prime rows with nonzero short weight')
    print(f'finite smooth log weights: {count_squarefree} squarefree triples, '
          f'maximum error {largest_error:.3g}')


if __name__ == '__main__':
    for expanded, label in ((False, 'old interior grid'), (True, 'separated central grid')):
        low, high, count, cells = mass(expanded)
        show(label, low, high)
        show('loss allowed for 0.027', low-Q('.027'), high-Q('.027'))
        print(f'  {count} rectangular boxes, {cells} unit eta-cells')
        if expanded:
            assert Q('.074242137') < low <= high < Q('.075176922')
            assert low-Q('.04724') > Q('.027')
            assert count == 11191 and cells == 580310
        else:
            assert Q('.030501663') < low <= high < Q('.030885499')
            assert low-Q('.00350') > Q('.027')
            assert count == 3949 and cells == 236940
    reverse_cap = (Q('.5')-Q('.15')-Q('.336'))**2*log_bounds(Q(3, 2))[1]
    reverse_cap /= 2*Q('.15')*Q('.336')*Q('.5')
    assert reverse_cap < Q('.001577') and 17*reverse_cap < Q('.027')
    show('two-tag reverse region model upper bound', reverse_cap, reverse_cap)
    reverse_rough_lower()
    physical_identities()
