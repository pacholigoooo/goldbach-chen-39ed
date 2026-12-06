"""Independent labelled-cell count and signed second-prime projection."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, gcd, isqrt, log, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "bilinear"))
from CheckRoughChenHalfMark import LEVEL, SCALE, log_bounds


def constants():
    ls = tuple(Q(n, SCALE) for n in log_bounds(Q(1207, 537)))
    ll = tuple(Q(n, SCALE) for n in log_bounds(Q(179, 71)))
    # The relative low-sieve errors can be made small enough to give additive .002.
    bmin, bmax = 1+ll[0]+ls[0]/2-Q(".002"), 1+ll[1]+ls[1]/2+Q(".002")
    vmax = 1+ll[1]+ls[1]/4+Q(".002")
    cmin, cmax = 1/bmax, 1/bmin
    assert cmin > Q(".425") and 1-2*cmin+cmax**2*vmax < Q(".54")
    assert Q(".99") * 2 * Q(".0048") / LEVEL > Q(".019")
    assert Q(".99") * 2 * Q(".0048") / LEVEL * cmin > Q(".008")
    split = Q(30, 61)
    assert split * Q(6, 5) == 1-split*Q(5, 6) == Q(36, 61)
    print("pair > .019, predicted term > .008, centred variance < .54; false exponent 36/61")


def chebyshev(order, x):
    earlier, current = Q(1), x
    for _ in range(1, order):
        earlier, current = current, 2*x*current-earlier
    return current if order else earlier


def unbuffered_quadrature(eta, intervals=256):
    # Independent floating-point comparison with the pre-reserve value. The integer
    # integral bounds, including the low-sieve tolerances, are in CheckSixthRootHalfMark.
    def simpson(f, left, right):
        if right <= left:
            return 0.0
        width = (right-left)/intervals
        total = f(left)+f(right)
        for j in range(1, intervals):
            total += (4 if j % 2 else 2)*f(left+j*width)
        return width*total/3
    g, level = .235, .4999
    def third(x, low):
        return log((1-x-low)/low)/(x*(1-x))
    def fourth(x, low):
        return simpson(lambda y: log((1-x-2*y)/y)/(x*y*(1-x-y)), low, (1-x)/3)
    value = log(level/eta-1) - .5*log(g*(level-eta)/(eta*(level-g)))
    for rank, inner in ((3, third), (4, fourth)):
        value -= simpson(lambda x: inner(x, x), g, 1/rank)
        value -= .5*simpson(lambda x: inner(x, g), eta, min(g, 1-(rank-1)*g))
    return value


def composite_gate_identities():
    # Test the Newton expansion, including points beyond the physical support.
    max_hits, order = 24, 7
    norm = chebyshev(order, Q(max_hits+1, max_hits-1))
    def gate(h):
        argument = Q(max_hits+1-2*h, max_hits-1)
        return 1-(chebyshev(order, argument)/norm)**2
    assert gate(0) == 0
    assert all(1-1/norm**2 <= gate(h) <= 1 for h in range(1, max_hits+1))
    differences = [gate(h) for h in range(2*order+1)]
    coefficients = []
    while differences:
        coefficients.append(differences[0])
        differences = [b-a for a, b in zip(differences, differences[1:])]
    assert all(abs(a) <= 2**i for i, a in enumerate(coefficients))
    for h in range(max_hits+4):
        assert gate(h) == sum(a*comb(h, i) for i, a in enumerate(coefficients) if i <= h)
    probabilities = [Q(1, p-1) for p in (11, 13, 17, 19, 23, 29)]
    counts = [Q(1)]
    for prob in probabilities:
        new = [Q(0)]*(len(counts)+1)
        for h, mass in enumerate(counts):
            new[h] += (1-prob)*mass
            new[h+1] += prob*mass
        counts = new
    by_outcome = sum(mass*gate(h) for h, mass in enumerate(counts))
    by_divisors = sum(a*sum(prod(subset) for subset in combinations(probabilities, i))
                      for i, a in enumerate(coefficients))
    assert by_outcome == by_divisors
    # Exponentiate the truncated log sum. The complementary-divisor identity is rational.
    for factors in ((11,), (7, 13), (5, 7, 13), (3, 5, 7, 13)):
        t = prod(factors)
        divisors = [(prod(group), (-1)**i) for i in range(len(factors)+1)
                    for group in combinations(factors, i)]
        def exponential_sum(cutoff):
            return prod(((cutoff/d)**mu for d, mu in divisors if d <= cutoff), start=Q(1))
        for cutoff in (Q(3), Q(10), Q(29, 3), Q(57), Q(70)):
            ratio = exponential_sum(cutoff)/exponential_sum(t/cutoff)**((-1)**len(factors))
            assert ratio == (t if len(factors) == 1 else 1)
    print("exact Chebyshev/Newton moments and squarefree Mobius complement identities passed")


def primes_up_to(top):
    sieve = bytearray(b"\1")*(top+1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(top)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\0" * (1+(top-p*p)//p)
    return [i for i in range(2, top+1) if sieve[i]]


def affine_primes(first, step, count, primes):
    flags = bytearray(b"\1") * count
    last = first + step*(count-1)
    for p in primes:
        if p*p > last:
            break
        if step % p == 0:
            assert first % p != 0
            continue
        j = -first * pow(step, -1, p) % p
        if j < count:
            flags[j::p] = b"\0" * (1+(count-1-j)//p)
    return flags


def half_score_twice(t, prime, primes, x):
    if prime:
        return 2
    for r in primes:
        if t % r:
            continue
        s = t//r
        if s == r or r**20 <= x**3:
            return 0
        for p in primes:
            if p*p > s:
                return 1 if r**250 <= x**71 else 2
            if s % p == 0:
                return 0
        raise AssertionError("incomplete cofactor sieve")
    raise AssertionError("unfactored composite")


def physical_projection():
    x = 10**11
    lo, hi = 5*x//6, 7*x//8
    primes = primes_up_to(isqrt(hi+8)+1)
    small = prod(p for p in primes if p <= 107)
    branch, base = (1, 1, 14), (11, 13, 17)
    baseline = calibrated = signed = companion = Q(0)
    pair_count = truth = false_fermat = 0
    for tag in (23, 29, 31, 37, 41, 43):
        step = 1050*tag
        residue = 647 + 1050*(-649*pow(1050, -1, tag) % tag)
        first = lo+1+(residue-lo-1) % step
        count = (hi-first)//step+1
        prime_flags = [
            affine_primes(first, step, count, primes),
            affine_primes(first+6, step, count, primes),
            affine_primes((first+8)//5, step//5, count, primes),
            affine_primes((first+2)//tag, step//tag, count, primes),
        ]
        n = sum_b = b_squared = both_b = prime_pair = four = 0
        totals = [0]*4
        for j in range(count):
            q = first+step*j
            t, u, v = q+6, (q+8)//5, (q+2)//tag
            if gcd(q*t*u*v, small) != 1:
                continue
            if any((q-a) % p in (0, 2) for p, a in zip(base, branch)):
                continue
            assert lo < q < t <= hi and v*tag == q+2 and u*5 == q+8
            flags = [a[j] for a in prime_flags]
            for i, flag in enumerate(flags):
                totals[i] += flag
            n += 1
            w = half_score_twice(t, flags[1], primes, x)
            sum_b += w
            b_squared += w*w
            both_b += flags[0]*w
            prime_pair += flags[0]*flags[1]
            four += prod(flags)
            if w and not flags[1]:
                assert pow(q, t-1, t) == pow(6, t-1, t)
                false_fermat += int(pow(q, t-1, t) == 1)
        assert n and sum_b and totals[1]
        c = Q(2*totals[1], sum_b)
        var = (totals[1]*(1-2*c) + c*c*Q(b_squared, 4))/n
        assert var >= 0
        other = Q(totals[2]*totals[3], n*n)
        baseline += Q(prod(totals), n**3)
        calibrated += other*c*Q(both_b, 2)
        signed += other*(prime_pair-c*Q(both_b, 2))
        companion += four-other*prime_pair
        pair_count += prime_pair
        truth += four
        print(f"s={tag}  n={n}  c={float(c):.7f}  residual_MSE/rho2={float(var*n/totals[1]):.7f}")
    assert calibrated+signed+companion == truth == 371
    assert Q(412489,1000) < baseline < Q(412490,1000)
    print(f"finite D_b={float(baseline):.9f}, pair={pair_count}, four={truth}, F6 false={false_fermat}")
    print(f"calibrated={float(calibrated):.9f}, signed={float(signed):.9f}, companion={float(companion):.9f}")


if __name__ == "__main__":
    constants()
    print("floating pre-reserve integral at eta=1/6 and .167:",
          *(f"{unbuffered_quadrature(eta):.10f}" for eta in (1/6, .167)))
    composite_gate_identities()
    physical_projection()
