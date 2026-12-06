"""Verify the fixed reduced forms and their actual integer representations."""

from functools import lru_cache
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod

from CheckPhysicalJointLambda2 import factors, primes_up_to


WHEELS = (347, 647, 353, 653)
MODULI = (4, 3, 5, 7)


def prime_sign(n, p):
    r = pow(n % p, (p-1)//2, p)
    return -1 if r == p-1 else r


def character(d, m):
    assert gcd(m, 420) == 1
    sign = 1 if m%4 == 1 else -1
    if d%5 == 0:
        sign *= prime_sign(m, 5)
    if d%21 == 0:
        sign *= prime_sign(m, 3)*prime_sign(m, 7)
    return sign


def reduced_forms(d):
    forms = []
    for a in range(1, isqrt(4*d//3)+1):
        for b in range(-(a//2), a//2+1):
            c, rem = divmod(b*b+d, a)
            if rem or c < a or gcd(a, 2*b, c) != 1:
                continue
            if b < 0 and (abs(2*b) == a or a == c):
                continue
            forms.append((a, 2*b, c))
    return forms


@lru_cache(maxsize=None)
def local_values(form, modulus):
    a, b, c = form
    return {(a*x*x+b*x*y+c*y*y)%modulus for x, y in product(range(modulus), repeat=2)}


def compatible(form, m):
    return all(m%modulus in local_values(form, modulus) for modulus in MODULI)


def table():
    result = {}
    eligible = {}
    for d, class_number in ((5, 2), (21, 4), (105, 8)):
        forms = reduced_forms(d)
        assert len(forms) == class_number
        by_residue = {}
        per_form = dict.fromkeys(forms, 0)
        for m in range(420):
            if gcd(m, 420) > 1:
                continue
            choices = [form for form in forms if compatible(form, m)]
            assert len(choices) == int(character(d, m) == 1)
            if choices:
                by_residue[m] = choices[0]
                per_form[choices[0]] += 1
        assert set(per_form.values()) == {48//class_number}
        eligible[d] = by_residue
    for wheel in WHEELS:
        for lift in (wheel, wheel+1050):
            q, t = lift%420, (lift+6)%420
            choices = [d for d in (1, 5, 21, 105) if character(d, q) == character(d, t) == 1]
            assert len(choices) == 1 and choices[0] != 1
            d = choices[0]
            f, g = eligible[d][q], eligible[d][t]
            assert f != g
            result[q] = d, f, g
            print('wheel, q mod 420, d, f, g', wheel, q, d, f, g)
    return result


def representations(form, d, m):
    a, middle, _ = form
    b = middle//2
    limit = isqrt(a*m//d)
    count = 0
    for y in range(-limit, limit+1):
        value = a*m-d*y*y
        z = isqrt(value)
        if z*z != value:
            continue
        count += (z-b*y)%a == 0
        if z:
            count += (-z-b*y)%a == 0
    return count


def signed_one_center(count):
    assert count%4 == 0
    j = count//4
    return F(2-j, j**10) if j else F(0)


def physical_rows(classes):
    x = 10**7
    lo, hi = 5*x//6, 7*x//8
    small = primes_up_to(isqrt(2*x+8))
    for n, wheel, arm in ((16500766, 647, 'A'), (16500760, 653, 'B')):
        stats = [0]*6
        signed = F(0)
        for q in range(lo+1+(wheel-lo-1)%1050, hi-5, 1050):
            t, p = q+6, n-q
            u, v = ((q+8)//5, q+2) if arm == 'A' else ((q+2)//5, q+8)
            if not (lo < 5*u-8 and 5*u-2 <= hi):
                continue
            groups = [factors(m, small) for m in (p, p+2, q, q+2, t, q+8)]
            vf = factors(v, small)
            if len(groups[0]) != 1 or len(groups[1]) > 2 or len(factors(u, small)) != 1:
                continue
            if len(vf) > 2 or (len(vf) == 2 and vf[0]**250 <= x**23):
                continue
            if len(vf) == 2:
                assert vf[0]**50000 < x**24999
            flat = [prime for group in groups for prime in group]
            if len(flat) != len(set(flat)):
                continue
            qf, tf = groups[2], groups[4]
            d, f, g = classes[q%420]
            f_count = representations(f, d, q)
            g_count = representations(g, d, t)
            for m, fs, count in ((q, qf, f_count), (t, tf, g_count)):
                assert count == 2*prod(1+character(d, prime) for prime in fs)
                assert (count%8 == 4) == (len(fs) == 1)
                short = sum(character(d, prod(sub)) for sub in product(*[(1, p0) for p0 in fs])
                            if prod(sub)**2 < m)
                assert count == 4*short
            norm = f_count*g_count//16
            genuine = int(len(qf) == len(tf) == 1)
            assert norm%2 == genuine
            rank_three = int(len(qf)+len(tf) <= 3)
            at_least_one = int(min(len(qf), len(tf)) == 1)
            assert 3*rank_three >= 4*int(norm != 0)-norm
            u_weight, v_weight = signed_one_center(f_count), signed_one_center(g_count)
            kernel = u_weight+v_weight-u_weight*v_weight
            eta = F(2, 4**10)
            assert at_least_one-(2*eta+eta*eta)*(1-at_least_one) <= kernel <= at_least_one
            signed += kernel
            add = [1, int(norm != 0), norm, genuine, at_least_one, rank_three]
            stats = [a+b for a, b in zip(stats, add)]
            if q in (8402753, 8443703, 8590703, 8625347):
                print('actual n, q, both representation counts', n, q, f_count, g_count)
        size, support, mass, both, one, rank_three = stats
        assert size == (13 if arm == 'A' else 12)
        assert both >= 2*support-mass and 3*rank_three >= 4*support-mass
        print('whole masked fiber N, Z, Y, both, at least one, rank at most three', n, *stats)
        print('ten-power exact signed one-prime lower', n, signed)


if __name__ == '__main__':
    eta = F(2, 4**10)
    assert (2*eta+eta*eta)*F(40, 23) < F(6635, 10**9)
    physical_rows(table())
