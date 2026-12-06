"""Direct integer checks for the fixed menus of principal norm forms."""

from fractions import Fraction
from itertools import product
from math import isqrt, prod

from CheckPhysicalJointLambda2 import factors, primes_up_to


def check_oriented_cosets():
    # A=C_n, A^2 consists of even translations. The second bit records a reflection.
    for size in (2, 4, 6, 8):
        for parities in ((0,), (1, 1), (1, 0, 1), (1, 1, 1)):
            fibers = [[(a, reflection) for a in range(parity, size, 2)
                       for reflection in (0, 1)] for parity in parities]
            successes = sum(all(reflection == 0 for _, reflection in row)
                            and sum(a for a, _ in row) % size == 0
                            for row in product(*fibers))
            expected = Fraction(1, 2**len(parities)*(size//2)) if sum(parities) % 2 == 0 else 0
            assert Fraction(successes, prod(map(len, fibers))) == expected
    print("oriented principal probabilities verified on 16 finite fibers")


def check_physical_points():
    x, n = 100_000_000, 150_000_124
    trial = primes_up_to(isqrt(2*x+8))
    assert x+x//2 < n <= 2*x and n % 30 == 4 and n % 7 not in (2, 4)

    def physical(q):
        t, u, v, p = q+6, (q+8)//5, q+2, n-q
        assert q % 4200 == 1397 and (q, t) == (5*u-8, 5*u-2)
        assert 5*x//6 < q < t <= 7*x//8
        decompositions = [factors(z, trial) for z in (q,t,u,v,p,p+2)]
        primes = [5]+sum(decompositions, [])
        assert len(primes) == len(set(primes))
        return decompositions

    q = 83_913_197
    assert physical(q) == [[q], [11,157,48589], [89,269,701],
                           [1301,64499], [66086927], [1483,44563]]
    assert any(p % 8 in (5,7) for p in physical(q)[1])
    assert q+6 == 6943**2+2*137*361**2

    q = 83_749_397
    fs = physical(q)
    assert fs == [[19,67,65789], [103,569,1429], [16749881],
                  [71,1179569], [66250727], [66250729]]
    assert any(p % 4 == 3 for p in fs[0]) and any(p % 8 in (5,7) for p in fs[1])
    assert q == 8169**2+4*401*103**2 and q+6 == 7757**2+2*113*323**2
    assert all(p % 8 == 1 and factors(p, trial) == [p] for p in (113, 137, 401))
    print("original window and six squarefree integer forms verified on both points")


if __name__ == "__main__":
    check_oriented_cosets()
    check_physical_points()
