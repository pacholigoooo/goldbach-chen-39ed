"""Rational coefficients of the whole semiprime band with the genuine left mask."""

from fractions import Fraction as Q
from math import factorial

from Chen39CentralTypeIICertificate import EULER_HI, LEVEL, check_euler
from Chen39DirectedParityCertificate import A, C


def main():
    check_euler()
    radius = LEVEL/2
    h = Q(35, 1000)
    no_label = 2 * EULER_HI**2 * A / (h * (radius-2*C-h)**2)
    single_label = 6 * EULER_HI**3 * A / (radius-2*C-h/2)**3
    assert no_label < Q(419977, 1000)
    assert single_label < Q(291093, 1000)
    print("true left Chen, high-only right companions, coefficients of kappa^2:",
          float(no_label), float(single_label))
    for k, upper in enumerate([Q(500, 1000), Q(478, 1000), Q(493, 1000)]):
        deep = 3+k
        effective_radius = radius - k*h/2 - (2-k)*h
        coefficient = factorial(deep) * EULER_HI**deep * A * C**2
        coefficient /= h**(2-k) * effective_radius**deep
        assert coefficient < upper
        print("true right companions, number of unique labels, coefficient of kappa^2:",
              k, float(coefficient))


if __name__ == "__main__":
    main()
