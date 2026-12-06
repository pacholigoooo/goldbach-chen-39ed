"""Exact finite Chebyshev/Walsh projection with centre and companion hits."""

from fractions import Fraction
from itertools import combinations, product
from math import prod

PRIMES = (13, 17, 19, 23, 29, 31, 37, 41)
BLOCK = (0, 1, 2, 3, 0, 1, 2, 3)


def vertex(mask):
    j = mask.bit_count()
    x = Fraction(2-j, 2)
    return (-1)**j * (4*x**3-3*x)


def coefficients():
    return {s: sum(vertex(v) * (-1)**((s & v).bit_count()) for v in range(16)) / 16
            for s in range(16)}


def direct(locked):
    states = {(0, 0): 1}
    for i,(p,block) in enumerate(zip(PRIMES, BLOCK)):
        # Free coordinate: one centre, one companion, p-6 neutral choices.
        transitions = ((-1,1), (1,1), (0,p-6)) if i not in locked else ((locked[i],1),)
        nxt = {}
        for (centre,mask), ways in states.items():
            for state, mass in transitions:
                key = (centre ^ (state == -1), mask ^ ((1 << block) if state == 1 else 0))
                nxt[key] = nxt.get(key,0) + ways*mass
        states = nxt
    return sum(w*(-1)**c*vertex(v) for (c,v),w in states.items())/sum(states.values())


def spectral(locked, coeff):
    total = Fraction(0)
    for s,value in coeff.items():
        local = []
        for i,(p,block) in enumerate(zip(PRIMES,BLOCK)):
            chosen = (s >> block) & 1
            if i in locked:
                negative = locked[i] == -1 or (locked[i] == 1 and chosen)
                local.append(-1 if negative else 1)
            else:
                local.append(Fraction(p-4-2*(1+chosen),p-4))
        total += value*prod(local)
    return total


def run():
    coeff = coefficients()
    assert coeff[0] == 0 and sum(abs(v) for v in coeff.values()) <= 15
    assert all(0 <= 1-(-1)**c*vertex(v) <= 2 for c in (0,1) for v in range(16))
    assert vertex(0) == 1 and all(vertex(1 << i) == 1 for i in range(4))
    for v in range(16):
        assert vertex(v) == sum(value*(-1)**((s&v).bit_count()) for s,value in coeff.items())
    rhs = lambda fixed: spectral(fixed, coeff)
    tests = 0
    for k in range(4):
        for pinned in combinations(range(len(PRIMES)),k):
            for assignment in product((-1,0,1),repeat=k):
                fixed = dict(zip(pinned,assignment))
                assert direct(fixed) == rhs(fixed)
                tests += 1
    return tests, sum(abs(v) for v in coeff.values()), direct({}), sorted(set(s.bit_count() for s,c in coeff.items() if c))


if __name__ == "__main__":
    print("Pinned CRT tests, exact Walsh norm, mean h, nonzero Fourier degrees:", run())
