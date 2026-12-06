"""Certify one frozen witness and both genuine left signs in all ten units mod 11."""

from functools import cache
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]/'tools'))
from CheckChen39LeastComposite import certified_arithmetic


X = 10**19
N = 15833336161338825256
T = 11
Q_CENTER = 13
SMALL_W = 83
# Each p is in the same original p+v=N window. The columns give prime w and w=83P.
ROWS = (
    (67, 7083337232288141003, 7083622586018853053),
    (79, 7083336878642698853, 7084284316403818703),
    (47, 7083338877036646403, 7084361272730465903),
    (37, 7083338727238748153, 7083374070458960453),
    (71, 7083348532107621953, 7083526559962777103),
    (61, 7083337063626597953, 7083533640491282153),
    (73, 7083337040075720603, 7083539850467804903),
    (41, 7083340391895642053, 7083594075497513753),
    (53, 7083348893659963103, 7083490693904048603),
    (43, 7083336283724675153, 7083533735330526653),
)


def main():
    arb, fmpz = certified_arithmetic()

    @cache
    def prime(n):
        assert fmpz(n).is_prime() == 1, n
        return n

    lx = arb(X).log()
    y_right = (lx/(1+lx.log())**4).exp()
    coarse = (arb(X).sqrt()/lx**5).floor()
    assert y_right < Q_CENTER and Q_CENTER*y_right < coarse and coarse == 19
    assert prime(T) < lx**40 and prime(Q_CENTER) != T
    assert X+X//2 < N <= 2*X and N % 30 == 16
    assert (N+8) % T == 3 and (N+10) % T == 5
    assert sorted(r % T for r,_,_ in ROWS) == list(range(1,T))
    assert SMALL_W**1250 >= X**121 and SMALL_W**625 < X**206
    lefts = set()
    root_checks = 0

    def original_window(p):
        v = N-p
        assert X//2 < p <= X and 5*X < 6*v and 8*v <= 7*X
        assert (p+2) % 5 == (v+2) % 5 == 0
        w, u = (p+2)//5, (v+2)//5
        assert w % 210 == u % 210 == 11 and (v+8) % T == 0
        prime(u)
        prime(v+6)
        assert T < prime((v+8)//T)
        return w, u, v

    for r, first, second in ROWS:
        assert r**25 > X**2 and r**10 <= X
        prime(r)
        for ell,p in ((1,first),(SMALL_W,second)):
            assert p not in lefts
            lefts.add(p)
            w,u,v = original_window(p)
            assert p % r == 0 and r < prime(p//r)
            assert (p//r) % T == (N+8)*pow(r,-1,T) % T
            assert v % Q_CENTER == 0 and prime(v//Q_CENTER) > coarse
            assert w % ell == 0 and ell < prime(w//ell)
            if ell > 1:
                prime(ell)
            atoms = [w,p,u,v,v+6,v+8]
            assert all(gcd(k,h) == 1 for i,k in enumerate(atoms) for h in atoms[i+1:])
            for center_divisor in (1,Q_CENTER):
                period = 5*210*T*center_divisor
                for modulus in (19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
                    if r == modulus or any((N+2*i) % modulus == 0 for i in range(6)):
                        continue
                    roots = set()
                    for k in range(modulus):
                        s = p//r+k*period
                        left, right = r*s,N-r*s
                        forms = (s,(left+2)//5,(right+2)//5,right+6,(right+8)//T,right//center_divisor)
                        if any(f % modulus == 0 for f in forms):
                            roots.add(left % modulus)
                    assert roots == {i % modulus for i in (0,-2,N+2,N+6,N+8,N)}
                    assert len(roots) == 6
                    root_checks += 1
        print(f'r={r}, r mod t={r%T}, s mod t={(N+8)*pow(r,-1,T)%T}, both signs verified')

    p_witness = 7500002818193032403
    w,u,q = original_window(p_witness)
    assert q == 8333333343145792853 and p_witness+q == N
    assert p_witness+2 == 5*prime(w) and q+2 == 5*prime(u)
    assert q+8 == prime(T)*prime((q+8)//T)
    for entry in (5,p_witness,q,q+6):
        prime(entry)
    print(f'20 original-window signed rows on n={N}, t={T}, and frozen p={p_witness}, q={q}')
    print(f'{prime.cache_info().currsize} distinct FLINT-certified primes, {root_checks} six-root checks; '
          't < (log X)^40')


if __name__ == '__main__':
    main()
