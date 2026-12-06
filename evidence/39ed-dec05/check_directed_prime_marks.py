"""Finite truth tables and rational constants for the two- and three-centre lower bounds."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, prod


def verify(k):
    indices = range(k)
    for rho in product((0, 1, -24), repeat=k):
        # At a zero of rho, both the true indicator and the tested product vanish.
        z = tuple(int(v == -24) for v in rho)
        exact = int(all(v == 1 for v in rho))
        total = sum(z)
        if k == 3:
            square_value = prod(rho)*(1-Q(total, 2))**2
            expected = 0 if 0 in rho else (1, -6, 0, -3456)[total]
            assert square_value == expected <= exact
        single = prod(1-Q(total, d) for d in range(2, k+1))
        assert prod(rho)*single == exact-Q(24, k)*int(0 not in rho and total == 1)
        for size in range(1, k+1):
            for E in combinations(indices, size):
                corner = prod(z[i] if i in E else 1-z[i] for i in indices)
                lower = prod(1-t for t in z) - (-1)**size*corner
                assert prod(rho)*lower == exact - 24**size*int(0 not in rho and corner)
    kappa_upper = Q(46653544162031, 5*10**17)
    loss = 2**k * factorial(k) * 5**(k-1) * kappa_upper
    cap = {2: Q(3733, 10**6), 3: Q(111969, 10**6)}[k]
    assert loss < cap
    print(k, 'centres:', 3**k, 'states, relative loss ceiling', loss, float(loss))


if __name__ == '__main__':
    verify(2)
    verify(3)

