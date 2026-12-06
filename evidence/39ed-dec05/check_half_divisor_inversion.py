"""Exact finite checks of the grouped divisor coefficients used for 39ed."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def subsets(n):
    return [s for r in range(n+1) for s in combinations(range(n), r)]


def mu_size(s):
    return (-1)**len(s)


def mask(x, k):
    return 1-(1-x)**k


def check_grouped():
    # Integral exponents emulate logarithms exactly. A nonintegral half avoids ties.
    exponents = (1, 2, 4, 5, 7)
    total = sum(exponents)
    all_sets = subsets(len(exponents))
    powers = (2, 3)
    checked = 0
    for group in all_sets:
        cost = sum(exponents[i] for i in group)
        coefficient = Q(0)
        for labels in all_sets:
            if not set(labels).issubset(group):
                continue
            partial = [Q(0), Q(0)]
            for term in all_sets:
                n = sum(exponents[i] for i in term)
                if 2*n > total or not set(term).issubset(labels):
                    continue
                z = 1-2*Q(n,total)
                for j in (1,2):
                    partial[j-1] += mu_size(term)*z**j
            score = prod(mask(x,k) for x,k in zip(partial,powers))
            coefficient += (-1)**(len(group)-len(labels))*score
        if 2*cost <= total:
            expected = 1-sum(mask(2*Q(exponents[i],total),powers[0]) *
                             mask(4*Q(exponents[i],total)*(1-Q(exponents[i],total)),powers[1])
                             for i in group)
            assert coefficient == mu_size(group)*expected
            checked += 1
    return checked


def omega_values(limit):
    big = [0]*(limit+1)
    distinct = [0]*(limit+1)
    for p in range(2,limit+1):
        if distinct[p]:
            continue
        for multiple in range(p,limit+1,p):
            distinct[multiple] += 1
        power = p
        while power <= limit:
            for multiple in range(power,limit+1,power):
                big[multiple] += 1
            power *= p
    return big,distinct


def check_multiplicities(limit=4000):
    big,distinct = omega_values(limit)
    for s in (1,2):
        restored = [0]*(limit+1)
        for d in range(1,limit+1):
            k = distinct[d]
            repeated = big[d]-k
            coefficient = sum((-1)**(k-j)*comb(k,j)
                              for j in range(min(k,s-repeated)+1))
            for n in range(d,limit+1,d):
                restored[n] += coefficient
        assert all(restored[n] == int(big[n]<=s) for n in range(1,limit+1))


if __name__ == '__main__':
    print('grouped half-divisor formula:', check_grouped(), 'exact short groups')
    check_multiplicities()
    gap = (1-Q(9,10)**64)**3 / Q(3,40)**2
    assert gap > 177
    print('multiplicity inversion: 4000 integers, both ranks; rectangle factor >177')
