"""Exact rational tests of the restricted short-face coefficients, wheel and moving head."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import factorial, gcd, lcm, prod

from CheckFees import log_bounds


@cache
def factors(n):
    result = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d += 1
    if n > 1:
        result.append(n)
    return tuple(result)


def mu(n):
    f = factors(n)
    return (-1)**len(f) if len(set(f)) == len(f) else 0


def phi(n):
    return prod(p-1 for p in set(factors(n)))*n//prod(set(factors(n)))


def divisors(n):
    return sorted({prod(s) for k in range(len(factors(n))+1) for s in combinations(factors(n), k)})


def lp(p):
    # The coefficient identities are linear in individual prime logarithms.
    return p+1


def lm(n):
    return sum(map(lp, factors(n)))


W, BASE, LOW, H = 30, 11, 11, 77
SMALL = (2, 3, 5, 7, 11)
C_STAR = -Q(7, 3)-sum(Q(lp(p), p) for p in SMALL)


def cprime(m):
    return C_STAR-sum(Q(lp(p), p) for p in set(factors(m)) if p > LOW)


def primitive_projection(q, masses):
    # Sum the masses against c_q(i-k), at every k. All computations stay rational.
    answer = [Q(0)]*q
    for d in divisors(q):
        coefficient = d*mu(q//d)
        if not coefficient:
            continue
        grouped = [Q(0)]*d
        for i, mass in enumerate(masses):
            grouped[i % d] += mass
        for k in range(q):
            answer[k] += coefficient*grouped[k % d]
    return answer


def ram(q, k):
    g = gcd(q, k)
    return mu(q//g)*phi(q)//phi(q//g)


def observed(d, q):
    period = lcm(d, q)
    m = W*period
    masses = [Q(0)]*q
    for i in range(period):
        w = BASE+W*i
        if (5*w-2) % d:
            continue
        g = gcd(w, m)
        if g == 1:
            masses[i % q] += 2*cprime(m)/phi(m)
        elif len(factors(g)) == 1 and g > LOW:
            masses[i % q] += Q(2*lp(g), g*phi(m//g))
    return primitive_projection(q, masses)


def predicted(d, q):
    qf = factors(q)
    squared = [p for p in set(qf) if qf.count(p) > 1]
    g = gcd(q, d)
    if squared:
        if len(squared) > 1 or qf.count(squared[0]) != 2:
            return [Q(0)]*q
        p = squared[0]
        if p <= LOW or d % p == 0:
            return [Q(0)]*q
        v = q//(p*p*g)
        amplitude = -Q(2*lp(p)*mu(v), p*(p-1)*phi(W*d)*phi(v))
    else:
        v = q//g
        amplitude = Q(2*mu(v), phi(W*d)*phi(v))*(cprime(W*d)-sum(lp(p) for p in factors(v) if p > LOW))
    root = next(i for i in range(q) if (5*(BASE+W*i)-2) % g == 0 and (BASE+W*i) % (q//g) == 0)
    return [amplitude*ram(q, k-root) for k in range(q)]


def check_wheel():
    count = 0
    moduli = (1, 7, 11, 13, 7*11, 7*13, 7**2, 11**2, 13**2, 7*13**2, 7**2*11**2)
    for d in (1, 7, 11, 77, 13, 91):
        harmonic = {}
        for q in moduli:
            actual = observed(d, q)
            assert actual == predicted(d, q), (d, q)
            count += q
            if H % q == 0:
                harmonic[q] = actual
        high = d//gcd(d, H)
        for i in range(H):
            w = BASE+W*i
            allowed = gcd(w, H) == 1 and (5*w-2) % gcd(d, H) == 0
            expected = 2*cprime(W*d)*H/(phi(W)*phi(H)*phi(high)) if allowed else 0
            assert sum(block[i % q] for q, block in harmonic.items()) == expected
    print(count, 'primitive projection values and', 6*H, 'full low-wheel masses verified')


def check_high_moments():
    large = (13, 17, 19, 23, 29)
    domain = SMALL+large
    r = 17
    unit = lambda p: Q(p, p-1)
    twin = lambda p: 1-Q(1, (p-1)**2)
    normalization = prod(unit(p)**2 if p <= LOW else twin(p) for p in domain)
    kr = prod(unit(p) if p <= LOW or p == r else twin(p) for p in domain)
    assert prod(map(unit, SMALL))*kr/((r-1)*normalization) == Q(1, r-2)
    gamma = Q(4, 7)
    c_star = -gamma-sum(Q(lp(p), p*(p-1)) for p in domain)-sum(Q(lp(p), p) for p in SMALL)
    integer_log_derivative = -sum(Q(lp(p), p-1) for p in SMALL)
    high_log_derivative = integer_log_derivative+sum(Q(lp(p), (p-1)*(p-2)) for p in large)
    assert high_log_derivative-gamma == c_star+sum(Q(2*lp(p), p*(p-2)) for p in large)
    assert integer_log_derivative-gamma == c_star+sum(Q(lp(p), p*(p-1)) for p in large)
    print('the marked Euler ratio, integer moment and totient moment agree exactly')


def check_moving_head():
    c = 31
    seen = defaultdict(int)
    for big_prime in range(101, 5000):
        if len(factors(big_prime)) != 1:
            continue
        w = c*big_prime
        p = 5*w-2
        if mu(p) == 0:
            continue
        for r in [f for f in factors(p) if f in (3, 7, 11, 13)]:
            s = p//r
            fs = factors(s)
            if len(fs) < 2:
                continue
            boundary = c*s//(fs[0]+1)
            if boundary <= w or not fs[0]*boundary < c*s < fs[0]*fs[1]*boundary:
                continue
            for cutoff in (boundary, 2*c*s):
                exact = sum(-mu(d)*mu(e)*Q(lm(d)**2, lm(w)**2)*Q(lm(e), lm(s))
                            for d in divisors(w) for e in divisors(s)
                            if d > c and e > 1 and (w//d)*(s//e) <= cutoff)
                selected = sum(Q(lp(a), lm(s)) for a in fs if a*cutoff < c*s)
                assert exact == Q(lp(big_prime)**2, lm(w)**2)*selected
                seen[bool(exact)] += 1
    assert all(seen[b] > 0 for b in (False, True))
    print(sum(seen.values()), 'integer long-head rows verified at both product cutoffs')


def archived_layer():
    # This positive layer consists entirely of composite s and cancels in the full comparison.
    # H_N-log N-gamma >= 1/(2(N+1)), by integrating 1/t-1/(k+1) on [k,k+1].
    n = 128
    gamma_upper = sum(Q(1,k) for k in range(1,n+1))-log_bounds(Q(n))[0]-Q(1,2*(n+1))
    assert gamma_upper < log_bounds(1/Q('.56141'))[0]
    assert Q('.56141')-Q(2,12*factorial(11)) > Q('.5614')
    assert 1+log_bounds(Q(2))[0]+Q(1,2) > 4*Q('.548')
    a, b, shift, high = Q('.08'), Q('.098999'), Q('.021001'), Q('.12')
    step = (b-a)/1000
    integral = Q(0)
    for k in range(1,1001):
        x = a+k*step
        length = high-x-shift
        radial = (1-x-shift)*length**2/2-length**3/3
        integral += step*radial/(x*(1-x))
    lower = Q('.5614')*Q('.548')*integral/Q('.02')**2
    assert lower > Q('.0100')
    print('archived composite-s check exceeds .0100; it has no net credit')


if __name__ == '__main__':
    check_wheel()
    check_high_moments()
    check_moving_head()
    archived_layer()
