"""Exact Christoffel polynomials for the switched semiprime measure."""
from fractions import Fraction as Q
from math import comb, factorial


def gram_moment(j):
    return Q(2**(j+1) * factorial(j+1)**2, factorial(2*j+3))


def solve_gram(k):
    n = k+1
    rows = [[gram_moment(i+j) for j in range(n)] + [Q(1)] for i in range(n)]
    for i in range(n):
        lead = rows[i][i]
        assert lead > 0
        rows[i] = [a/lead for a in rows[i]]
        for j in range(n):
            if j == i:
                continue
            mult = rows[j][i]
            rows[j] = [a-mult*b for a, b in zip(rows[j], rows[i])]
    kernel = sum(row[-1] for row in rows)
    poly = [Q(0)] + [row[-1]/kernel for row in rows]
    assert sum(poly) == 1
    integral = sum(poly[i]*poly[j]*gram_moment(i+j-2)
                   for i in range(1, n+1) for j in range(1, n+1))
    assert integral == 1/kernel
    return poly, integral


def bernstein_bound(poly, intervals=32):
    """Bound |P| by the max of local Bernstein control-point magnitudes."""
    degree = len(poly)-1
    step = Q(1, 2*intervals)
    bound = 0
    for i in range(intervals):
        x = i*step
        local = [sum(poly[j]*comb(j,h)*x**(j-h)*step**h
                     for j in range(h, degree+1)) for h in range(degree+1)]
        for j in range(degree+1):
            b = sum(local[h]*Q(comb(j,h), comb(degree,h)) for h in range(j+1))
            bound = max(bound, abs(b))
    return bound


if __name__ == "__main__":
    model = 2 * Q(1,70) / (1 - Q(175,249))
    assert model < Q(97,1000)
    improved = 2*Q(4453,2500)*Q(1,1000)/(Q(2499,10000)-Q(105,1000))
    assert improved < Q(247,10000)
    for k in range(0, 9):
        poly, integral = solve_gram(k)
        bound = bernstein_bound(poly)
        assert bound <= Q(1,2)
        print(k, "degree", k+1, "bad mass", float(Q(97,1000)*integral),
              "dominant-colour bad mass", float(Q(247,10000)*integral),
              "max abs on semiprimes", float(bound),
              "exact integral", integral)
    cheb = [1, 3]
    for degree in range(2, 17):
        cheb.append(6*cheb[-1]-cheb[-2])
    for degree in (5, 6, 8, 10, 12, 16):
        diag = sum(Q(1,cheb[i]*cheb[level-i])
                   for level in (degree-1, degree) for i in range(level+1))
        amplitude = max(Q(1,cheb[degree]), diag/2)
        fee = Q(247,30000)*amplitude**2
        print("squared total degree", 2*degree+4,
              "diagonal moment false fee", float(fee))
