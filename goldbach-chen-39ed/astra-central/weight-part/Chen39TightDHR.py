"""Outward DHR bounds using the fine published dimension-two parameters."""

from fractions import Fraction as Q


ALPHA = Q(535772744559446184227, 10**20)
BETA = Q(426645028414864191641, 10**20)
TRUNCATION = Q(1, 10**20)


def ceiling_div(n, d):
    return -(-n//d)


def dhr_envelopes(mesh=32000, scale=10**14, end=14):
    # Booker and Browning, arXiv:1511.00601v2 ancillary dhr.html, dimension 2.
    alpha_lo, alpha_hi = (ALPHA*mesh).__floor__(), ((ALPHA+TRUNCATION)*mesh).__ceil__()
    beta_lo, beta_hi = (BETA*mesh).__floor__(), ((BETA+TRUNCATION)*mesh).__ceil__()
    assert 5*mesh < alpha_lo < alpha_hi < 6*mesh
    hi = end*mesh
    base_lo, base_hi = [scale]*(alpha_hi+1), [scale]*(alpha_hi+1)
    for i in range(2*mesh+1, alpha_hi+1):
        j = i-1
        debit_lo = 2*(j-2*mesh)**2*base_lo[i-2*mesh]//j**3
        debit_hi = ceiling_div(2*(i-2*mesh)**2*base_hi[j-2*mesh], i**3)
        base_lo[i] = base_lo[j]-debit_hi
        base_hi[i] = base_hi[j]-debit_lo
        assert 0 < base_lo[i] <= base_hi[i]

    F_lo, F_hi, f_lo, f_hi = ([0]*(hi+1) for _ in range(4))
    a_lo, a_hi = scale**2//base_hi[alpha_lo], ceiling_div(scale**2, base_lo[alpha_hi])
    b_lo = b_hi = 0
    for i in range(1, hi+1):
        j = i-1
        if i <= alpha_lo:
            F_lo[i] = scale**2*mesh**2//(base_hi[i]*i**2)
            F_hi[i] = ceiling_div(scale**2*mesh**2, base_lo[i]*i**2)
        else:
            if j >= alpha_hi:
                a_lo += 2*j*f_lo[j-mesh]//mesh**2
            a_hi += ceiling_div(2*i*f_hi[i-mesh], mesh**2)
            F_lo[i], F_hi[i] = a_lo*mesh**2//i**2, ceiling_div(a_hi*mesh**2, i**2)

        if j >= beta_hi:
            b_lo += 2*j*F_lo[i-mesh]//mesh**2
        if j >= beta_lo:
            b_hi += ceiling_div(2*i*F_hi[j-mesh], mesh**2)
        f_lo[i], f_hi[i] = b_lo*mesh**2//i**2, ceiling_div(b_hi*mesh**2, i**2)
        assert F_lo[i] <= F_hi[i] and f_lo[i] <= f_hi[i]
    return F_lo, F_hi, f_lo, f_hi

