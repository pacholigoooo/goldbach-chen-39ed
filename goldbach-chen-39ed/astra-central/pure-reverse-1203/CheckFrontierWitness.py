"""Certify eight physical rows at the same D_s=X^.20 and D_w=X^.12, using one FLINT thread."""

from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]/'tools'))
from CheckChen39CompanionFibers import ROWS, TAG
from CheckChen39LeastComposite import X, certified_arithmetic


R = 1000003
MARKERS = (10000019, 10001053)
# (smaller w-prime or 1, larger w-prime, small s-factors, largest s-prime).
LEFT = (
    (1, 1500000000000000000000000000000000000000000029799743367059038927323611,
     MARKERS, 74991735871585967363476505809941484430310054954193),
    (100003, 14999550013499595012149635510934671959852947543444958028042654187,
     MARKERS, 74991735871585967363476505809941484430368762653943),
    (30000000000000000000000000000000029, 50000000000000000000000010285536629,
     (), 7499977500067499797500609041003378589864230407308778073667270401),
    (1, 1500000000000000000000000000000000000000000000000000000000328276904531,
     (), 7499977500067499797500607498177505467483597549207352377944507551),
)


def divisors_with_mobius(factors):
    return [(prod(group), (-1)**size) for size in range(len(factors)+1)
            for group in combinations(factors, size)]


def main():
    arb, fmpz = certified_arithmetic()

    @cache
    def prime(p):
        assert fmpz(p).is_prime() == 1, p
        return p

    assert X == 10**70
    assert R**25 > X**2 and R**10 <= X and prime(R)
    log_x = arb(X).log()
    assert 160 < log_x < 170 and (log_x/(1+log_x.log())**4).exp() < 2
    assert TAG < 160**40 < log_x**40
    targets = set()
    for small, large, markers, last in LEFT:
        wf = (large,) if small == 1 else (small, large)
        sf = (*markers, last)
        assert tuple(sorted(set(wf))) == wf and tuple(sorted(set(sf))) == sf
        w, s = prod(map(prime, wf)), prod(map(prime, sf))
        p = R*s
        assert p == 5*w-2 and X//2 < p <= X and w % 210 == 11 and gcd(p, w) == 1
        assert p % (R*R) != 0
        assert [a for a in sf if a**5 <= X] == list(markers)
        lw, ls = arb(w).log(), arb(s).log()
        g = arb(0)
        selected = arb(0)
        for d, mu_d in divisors_with_mobius(wf):
            for e, mu_e in divisors_with_mobius(sf):
                m = (w//d)*(s//e)
                if d**25 <= X**3 or e**5 <= X or m**100 > X**101:
                    continue
                term = -mu_d*mu_e*(arb(d).log()/lw)**2*arb(e).log()/ls
                g += term
                if not markers and (len(wf) == 1 and d == w or len(wf) == 2 and d in wf):
                    selected += term
        if markers:
            assert all(a**10 > X and a**500 <= X**99 for a in markers)
            assert last**2 > X
            row = sum((arb(a).log()/ls for a in markers), arb(0))
            if small != 1:
                assert small**1000 > X and small**25 <= X**3
                z = arb(small).log()/lw
                row *= -(2*z-z**2)
            assert abs(g-row) < arb(10)**-32
            assert (g > 0 if small == 1 else g < 0)
        elif small == 1:
            assert abs(g+1) < arb(10)**-32 and abs(selected+1) < arb(10)**-32
        else:
            assert small**10 >= X and small**100 >= X**13
            z = arb(small).log()/lw
            assert arb('.45') < z < arb('.5')
            assert abs(g-2*z*(1-z)) < arb(10)**-32
            assert selected < -arb(1)/2 and g > 0

        for arm, (_, v, vf, _) in (('+', ROWS[1]), ('-', ROWS[3])):
            n = p+v
            assert n % 30 == 16 and X+X//2 < n <= 2*X
            assert n not in targets
            targets.add(n)
            assert 5*X < 6*v and 8*v <= 7*X and (v+2) % 5 == 0
            assert (v+2)//5 % 210 == 11 and prime((v+2)//5) and prime(v+6)
            assert (v+8) % TAG == 0 and prime(TAG) <= prime((v+8)//TAG)
            assert gcd(w,v) == gcd(p,v*(v+2)*(v+6)*(v+8)) == 1
            if arm == '+':
                assert len(vf) == 3 and 2 < vf[0] < vf[1] < vf[2] <= isqrt(X)//170**5
                assert prod(map(prime, vf)) == v
            else:
                q, = vf
                assert v % q == 0 and 2*prime(q) <= isqrt(X)//170**5
                assert prime(v//q) > isqrt(X)//160**5
            print(f'n={n}, B={arm}, t={TAG}, Omega(w)={len(wf)}, '
                  f'Omega(s)={len(sf)}, bare sign={"+" if g > 0 else "-"}')
    assert len(targets) == 8
    print(f'8 different targets, {prime.cache_info().currsize} FLINT-certified primes; '
          'the finite tag is below the asymptotic threshold')


if __name__ == '__main__':
    main()
