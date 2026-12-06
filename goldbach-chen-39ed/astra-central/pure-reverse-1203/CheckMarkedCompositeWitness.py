"""Certify five completely factored rough-composite rows in the original X=10^70 window."""

import sys
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]/'tools'))
from CheckChen39CompanionFibers import ROWS, TAG
from CheckChen39LeastComposite import X, certified_arithmetic


NU = 15500155398199205959914437961277205153687354843363313996755944184470156
EIGHT = (1000003, 1001041, 1002061, 1003091, 1004137, 1005161, 1006189,
         6850335695109779162203836257)
COMMON = (10020013, 10040011, 10060009, 10080011, 10100009)


def main():
    arb, fmpz = certified_arithmetic()  # existing project FLINT, one thread

    @cache
    def prime(n):
        assert fmpz(n).is_prime() == 1, n
        return n

    lx = arb(X).log()
    assert 160 < lx < 170 and (lx/(1+lx.log())**4).exp() < 2
    d_min, d_max = isqrt(X)//170**5, isqrt(X)//160**5

    def inspect(right, p_factors, wsmall, kind, expected_sign, expected_marks, expected_inner=0):
        _, v, center, _ = right
        p = prod(prime(f) for f in p_factors)
        assert tuple(sorted(set(p_factors))) == p_factors
        n = p+v
        assert X+X//2 < n <= 2*X and n % 30 == 16
        assert X//2 < p <= X and 5*X < 6*v and 8*v <= 7*X
        for h in (p+2, v+2):
            assert h % 5 == 0 and h//5 % 210 == 11
        w, u = (p+2)//5, (v+2)//5
        prime(u)
        prime(v+6)
        assert (v+8) % TAG == 0
        assert prime(TAG) <= prime((v+8)//TAG)
        if len(center) == 3:
            assert prod(prime(f) for f in center) == v
            assert 2 < center[0] < center[1] < center[2] <= d_min
            mu_v = -1
        else:
            q = prime(center[0])
            assert v % q == 0 and 2*q <= d_min and prime(v//q) > d_max
            mu_v = 1
        if wsmall == 1:
            prime(w)
            mu_w = -1
        else:
            assert w % wsmall == 0 and prime(wsmall) < prime(w//wsmall)
            mu_w = 1
        assert gcd(w, v) == 1 and mu_v*mu_w == expected_sign
        assert gcd(p, v*(v+2)*(v+6)*(v+8)) == 1
        # X=10^70. These integer powers test the two angular endpoints exactly.
        assert X == 10**70
        marks = sum(f < 10**8 and f**640 >= 10**3493 and f**3200 < 10**24451
                    for f in p_factors)
        assert marks == expected_marks
        low_inner, high_inner = arb(5489)/51200, arb(69361)/640000
        inner = 0
        for factor in p_factors:
            angle = arb(factor).log()/lx
            if low_inner < angle and angle < high_inner:
                inner += 1
            else:
                assert angle < low_inner or high_inner < angle
        assert inner == expected_inner
        low = p_factors[0]
        assert low**6000 >= X**499
        kept = len(p_factors) <= 6 or len(p_factors) == 7 and low**100 < X**9
        assert ('remaining' if kept else 'debited') == kind
        print(f'n={n}, t={TAG}, center={len(center) if len(center)==3 else 2}, '
              f'Omega(p)={len(p_factors)}, mu(wv)={expected_sign:+}, {kind}, '
              f'marks={marks}, inner={inner}, 3*weighted sign={(3-marks)*expected_sign:+}, '
              f'3*inner-test sign={(3-marks-2*inner)*expected_sign:+}')
        return n

    assert inspect(ROWS[1], EIGHT, 1, 'debited', 1, 7) == NU
    second = NU-ROWS[2][1]
    q = 10000721
    assert second % q == 0
    assert inspect(ROWS[2], (q, second//q), 10003001, 'remaining', -1, 1) == NU
    inspect(ROWS[3], (10000019, *COMMON, 6793813271178697131101605699),
            10000000000099, 'debited', 1, 6)
    inspect(ROWS[3], (1000081, *COMMON, 67932759101137416520076139551),
            10000867, 'remaining', 1, 6)
    assert prime.cache_info().currsize == 43
    collar_factors = (33000001, 227272720385675139828026065817391944927516820378278170356012503)
    collar_n = 16000000000026460082320397083333339176601512108712500000344765444892706
    assert inspect(ROWS[1], collar_factors, 1, 'remaining', 1, 1, 1) == collar_n
    assert TAG < 160**40
    print(f'distinct FLINT-certified primes={prime.cache_info().currsize}, t below asymptotic Z')


if __name__ == '__main__':
    main()
