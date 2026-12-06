"""Optimize the full companion J2 on the prepared, one-prime middle tag."""

from fractions import Fraction as Q
from math import comb, factorial

from Chen39ActualCentralFee import RADIUS
from Chen39CentralTypeIICertificate import EULER_HI
from Chen39DirectedParityCertificate import A


def beta_moment(k):
    """Integral of z**k / sqrt(1-2*z) on [0, 1/2]."""
    return Q(2**k * factorial(k)**2, factorial(2*k+1))


def solve_gram(matrix):
    """Solve G x = 1 using the positive definite Gram matrix."""
    n = len(matrix)
    table = [row.copy()+[Q(1)] for row in matrix]
    for j in range(n):
        pivot = table[j][j]
        assert pivot > 0
        table[j] = [value/pivot for value in table[j]]
        for i in range(n):
            if i != j:
                multiplier = table[i][j]
                table[i] = [x-multiplier*y for x, y in zip(table[i], table[j])]
    inverse_ones = [row[-1] for row in table]
    integral = 1/sum(inverse_ones)
    coefficients = [x*integral for x in inverse_ones]
    assert sum(coefficients) == 1
    assert all(sum(g*b for g,b in zip(row, coefficients)) == integral for row in matrix)
    return [Q(0)]+coefficients, integral


def score_degree(degree):
    gram = [[beta_moment(i+j+1)-beta_moment(i+j+2) for j in range(degree)]
            for i in range(degree)]
    coefficients, integral = solve_gram(gram)
    # Exact Bernstein upper envelope of P on [0,1/2].
    bernstein = [sum(coefficients[j]*Q(comb(k,j), 2**j*comb(degree,j))
                     for j in range(k+1)) for k in range(degree+1)]
    return coefficients, integral, max(map(abs, bernstein))


def frozen_rate(c):
    h = Q(63, 1000)
    untagged = EULER_HI*c**2/(h*(RADIUS-A-h))
    tagged = 2*EULER_HI**2*c**2/(RADIUS-h/2-A)**2 * (2*(h-c)-h**2+c**2)
    return untagged+tagged


def main():
    for degree in (3, 4, 6, 8, 10):
        poly, integral, supremum = score_degree(degree)
        p14 = 2*frozen_rate(Q(15,10000))*integral
        p13 = 2*frozen_rate(Q(22,10000))*integral
        print("degree, rational integral, P14 raw deficit, P13 raw deficit, upper sup:",
              degree, integral, float(p14), float(p13), float(supremum))
        if degree == 6:
            print("degree-six coefficients in ascending order:", *map(str, poly))
            assert p14 < Q(883, 10**14) and p13 < Q(1897, 10**14)
            assert supremum < Q(201, 100000)
        if degree == 10:
            assert p14 < Q(652, 10**20) and p13 < Q(1400, 10**20)
        assert supremum <= 1


if __name__ == "__main__":
    main()
