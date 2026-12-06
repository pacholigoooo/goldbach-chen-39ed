"""Outward lower budget for a three-sieve vector start."""

from fractions import Fraction as Q
from math import ceil, factorial, isqrt


MESH = 2048
SCALE = 10**14
SUPPORTING_SLOPE = Q('.161')


def log_enclosure(lower, upper):
    zl = (lower - SCALE)*SCALE // (lower + SCALE)
    zu = ceil(Q((upper - SCALE)*SCALE, upper + SCALE))
    zl2 = zl*zl // SCALE
    zu2 = ceil(Q(zu*zu, SCALE))
    left, right, lo, hi = zl, zu, 0, 0
    for k in range(1, 48, 2):
        lo += 2*left // k
        hi += ceil(Q(2*right, k))
        left = left*zl2 // SCALE
        right = ceil(Q(right*zu2, SCALE))
    hi += ceil(Q(2*right*SCALE, 49*(SCALE - zu2)))
    return lo, hi


def half_sieve_ratios_upper():
    arsinh = {}
    for i in range(MESH, 3*MESH + 1):
        x = isqrt(i*SCALE*SCALE // MESH)
        y = isqrt((i - MESH)*SCALE*SCALE // MESH)
        arsinh[i] = log_enclosure(x + y, x + y + 2)

    upper_sieve_lower = SCALE
    ratios = []
    for i in range(MESH, 3*MESH):
        ratios.append(min(Q(1), Q(arsinh[i+1][1], upper_sieve_lower)))
        if i >= 2*MESH:
            root_upper = isqrt((i+1)*(i+1-MESH)*SCALE*SCALE) + 1
            upper_sieve_lower += arsinh[i-MESH][0]*SCALE // (2*root_upper)
    return ratios


def half_sieve_cost(cutoff, ratios):
    return min(3*cutoff - SUPPORTING_SLOPE,
               min(cutoff*Q(MESH+i, MESH) - SUPPORTING_SLOPE*ratio
                   for i, ratio in enumerate(ratios)))


def linear_sieve_cost(cutoff):
    entries = []
    for i in range(MESH):
        lower = Q(i, MESH)
        upper = Q(i+1, MESH)
        exp_lower = sum(lower**j / factorial(j) for j in range(10))
        entries.append(cutoff*(1 + exp_lower) - SUPPORTING_SLOPE*upper)
    return min(entries)


def main():
    ratios = half_sieve_ratios_upper()
    cost = (half_sieve_cost(Q('.036'), ratios) + half_sieve_cost(Q('.136'), ratios)
            + 2*SUPPORTING_SLOPE)
    for cutoff, threshold in [('.090', '.500845875'), ('.0897', '.500008312')]:
        answer = cost + linear_sieve_cost(Q(cutoff))
        report = answer.numerator*10**9 // answer.denominator
        assert answer > Q(threshold)
        print(cutoff, 'required vector-start level in 1e-9, rounded down:', report)


if __name__ == '__main__':
    main()
