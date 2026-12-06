"""Rational Dickman enclosures, prime-power CRT identities and a physical partition."""

from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, log, prod

from CheckPhysicalMobiusFibers import A_ROW, B_ROW, W, X, factor, prime, right_rows


def outward_decimal(value, upper=True, places=11):
    scale = 10**places
    num, den = value.numerator*scale, value.denominator
    integer = -(-num//den) if upper else num//den
    sign = '-' if integer < 0 else ''
    whole, decimal = divmod(abs(integer), scale)
    return f'{sign}{whole}.{decimal:0{places}d}'


def dickman_bounds(grid=16384, maximum=8):
    # At j/grid, integrate rho on the preceding unit interval using its monotonicity.
    scale = 10**24
    lower = deque([scale]*grid)
    upper = deque([scale]*grid)
    low_sum = high_sum = grid*scale
    wanted = {i*grid//4 for i in range(16, 4*maximum+1)}
    bounds = {}
    for j in range(grid+1, maximum*grid+1):
        hi = (high_sum+j-1)//j
        lo = (low_sum-lower[0])//(j-1)
        assert 0 <= lo <= hi
        low_sum += lo-lower.popleft()
        high_sum += hi-upper.popleft()
        lower.append(lo)
        upper.append(hi)
        if j in wanted:
            bounds[Q(j, grid)] = Q(lo, scale), Q(hi, scale)
    return bounds


def verify_local_fourier():
    # A polynomial modulo the primitive ell^k-th cyclotomic polynomial vanishes
    # exactly when its coefficients are constant on each fibre modulo ell^(k-1).
    count = 0
    for ell in (3, 7, 11, 13):
        root_p = 2*pow(5, -1, ell) % ell
        for k in range(5):
            q = ell**k
            for divides_sieve in (False, True):
                lift = max(ell**2, q)
                unit = [Q(0)]*q
                marked = [Q(0)]*q
                for w in range(lift):
                    if divides_sieve and w % ell != root_p:
                        continue
                    if w % ell:
                        unit[w % q] += Q(ell, lift*(ell-1))
                    elif w % ell**2:
                        marked[w % q] += Q(ell**2, lift*(ell-1))
                delta = [m-u for m, u in zip(marked, unit)]
                expected_u = [Q(0)]*q
                expected_d = [Q(0)]*q
                if divides_sieve and k <= 1:
                    expected_u[root_p % q] = Q(1, ell-1)
                    expected_d[root_p % q] = -Q(1, ell-1)
                elif not divides_sieve:
                    if k == 0:
                        expected_u[0] = 1
                    elif k == 1:
                        expected_u[0], expected_d[0] = -Q(1, ell-1), Q(ell, ell-1)
                    elif k == 2:
                        expected_d[0] = -Q(1, ell-1)
                for actual, expected in ((unit, expected_u), (delta, expected_d)):
                    dif = [a-b for a, b in zip(actual, expected)]
                    if k == 0:
                        assert dif == [0]
                    else:
                        step = q//ell
                        assert all(dif[j] == dif[j % step] for j in range(step, q))
                    count += 1
    print(f'exact local primitive identities={count}, including conductors ell^2, ell^3, ell^4')


def verify_physical_model():
    # Independent rational labels check the degree-one logarithmic identity.
    primes = (3, 7, 11)
    labels = {p: Q(p+5, 2*p+1) for p in primes}
    level = prod(primes)
    haar = {p: Q(p, p-1) for p in primes}
    c = Q(-17, 5)
    common = prod(haar.values())
    for w in range(level**2):
        u = {p: haar[p] if w % p else Q(0) for p in primes}
        v = {p: (p*haar[p] if w % p == 0 and w % (p*p) else 0)-u[p] for p in primes}
        lhs = c*prod(u.values())+sum(labels[p]/p*v[p]*prod(u[h] for h in primes if h != p)
                                          for p in primes)
        g = gcd(level, w)
        rhs = common*(c-sum(labels[p]/p for p in primes)) if g == 1 else Q(0)
        if g in primes and w % (g*g):
            rhs = common*labels[g]
        assert lhs == rhs
    print(f'exact completed wheel classes={level**2}')


@lru_cache(maxsize=16000)
def left_data(w):
    w_factors = factor(w)
    p = 5*w-2
    p_factors = factor(p)
    if len(w_factors) == 1:
        return -1., p_factors
    if len(w_factors) == 2 and w_factors[0] < w_factors[1]:
        return 2*prod(log(r) for r in w_factors)/log(w)**2, p_factors
    return 0., p_factors


def verify_true_partition():
    _, _, rows = right_rows()
    mid = (7*X//4+4-5*(A_ROW+B_ROW))//(5*W)
    cut = 13  # exercises both physical branches at this finite X
    counts = [0, 0]
    for k in range(mid-40, mid+41):
        n = 5*(A_ROW+B_ROW+W*k)-4
        sums = [0., 0., 0.]
        for j, _, sign, mass, v in rows:
            w = B_ROW+W*(k-j)
            p = 5*w-2
            assert p+v == n
            if not (X//2 < p <= X and gcd(w, v) == 1):
                continue
            value, factors_p = left_data(w)
            if not value or factors_p[0] <= cut:
                continue
            row = -sign*mass*value
            sums[0] += row
            branch = 1 if prime(p) else 2
            assert (len(factors_p) == 1) == (branch == 1)
            sums[branch] += row
            counts[branch-1] += 1
        assert abs(sums[0]-sums[1]-sums[2]) < 1e-7
    assert min(counts) > 0
    print(f'physical targets=81, finite cut={cut}, prime rows={counts[0]}, rough composite rows={counts[1]}')


def main():
    theta, arc, edge = Q('.08'), Q('.41'), Q('.164')
    assert theta+2*edge < arc and Q(1, 2)+theta+arc == Q('.99')
    assert 1-edge/2+theta == Q('.998') and 2*arc < 1
    rho = dickman_bounds()
    for s in (Q(25, 4), Q(13, 2), Q(7), Q(8), Q(9)):
        low, high = (2*r/theta for r in rho[s-1])
        print(f's={s}, z=X^({theta/s}), fee in [{outward_decimal(low, False)}, {outward_decimal(high)}]')
    fee_81 = 2*rho[Q(11, 2)][1]/theta
    fee_87 = 2*rho[Q(6)][1]/theta
    assert fee_81 < Q('.00215133') and fee_81/Q('.13087250') < Q('.01644')
    assert fee_87 < Q('.00049147') and fee_87/Q('.13087250') < Q('.003756')
    assert (Q(1, 21)-Q('.02')-Q('.01644'))/2 > Q('.00558')
    assert (Q(1, 21)-Q('.03')-Q('.003756'))/2 > Q('.00693')
    assert 2*rho[Q(6)][1]/Q('.04') < Q('.00098294')
    verify_local_fourier()
    verify_physical_model()
    verify_true_partition()


if __name__ == '__main__':
    main()
