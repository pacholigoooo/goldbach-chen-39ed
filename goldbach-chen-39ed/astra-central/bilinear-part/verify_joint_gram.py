"""Exact total-degree optimization for the coupled genuine semiprime fees."""
from fractions import Fraction as Q
from math import comb, factorial


def moment(index):
    return Q(2**(index+1)*factorial(index+1)**2, factorial(2*index+3))


def solve_positive(matrix, rhs):
    """Exact symmetric elimination with positive pivots and back substitution."""
    n = len(rhs)
    rows = [row.copy() for row in matrix]
    out = rhs.copy()
    for i in range(n):
        pivot = rows[i][i]
        assert pivot > 0
        for j in range(i+1,n):
            factor = rows[i][j]/pivot
            out[j] -= factor*out[i]
            for k in range(j,n):
                rows[j][k] -= factor*rows[i][k]
    for i in range(n-1,-1,-1):
        out[i] = (out[i]-sum(rows[i][j]*out[j] for j in range(i+1,n)))/rows[i][i]
    return out


def kernel_sup(degree, lower, intervals=32):
    size = degree+1
    gram = [[moment(i+j) for j in range(size)] for i in range(size)]
    poly = [Q(0)]*(2*degree+3)
    for i in range(size):
        column = solve_positive(gram,[Q(int(k==i)) for k in range(size)])
        for j,c in enumerate(column):
            poly[2+i+j] += c
    order = len(poly)-1
    step = (Q(1,2)-lower)/intervals
    sup = Q(0)
    for idx in range(intervals):
        a = lower+idx*step
        local = [sum(poly[j]*comb(j,k)*a**(j-k)*step**k
                     for j in range(k,order+1)) for k in range(order+1)]
        for j in range(order+1):
            control = sum(local[k]*Q(comb(j,k),comb(order,k)) for k in range(j+1))
            sup = max(sup, control)
    return sup


def marked_moment(index, lo, hi):
    power = index+2
    return 2**power*sum((-1)**j*comb(power,j)
                        *(hi**(power+j)-lo**(power+j))/(power+j)
                        for j in range(power+1))


def exact_kernel_sup(degree):
    return sum(Q((2*i+1)*(4*i+3),4*(i+1))*Q(comb(2*i,i),4**i)**2
               for i in range(degree+1))


def optimal(degree):
    # p_ij=(x^i y^j+x^j y^i)/2 even for i=j, so every basis entry is 1 at (1,1).
    basis = [(i,j) for i in range(degree+1) for j in range(i,degree+1-i)]
    single = Q(299,10**6)
    h,c = Q(7,100),Q(1,1000)
    high_sup = kernel_sup(degree,2*h*(1-h))
    assert high_sup == exact_kernel_sup(degree)
    high_coefficient = Q(336,10**6)*high_sup
    mu = [moment(i) for i in range(2*degree+1)]
    small = [marked_moment(i,c,h) for i in range(2*degree+1)]
    def entry(ij,kl):
        i,j = ij
        k,l = kl
        cross = (mu[i+k]*mu[j+l]+mu[i+l]*mu[j+k])/2
        axes = (mu[i+k]+mu[j+l]+mu[i+l]+mu[j+k])/2
        marked = (mu[i+k]*small[j+l] + mu[j+l]*small[i+k]
                  + mu[i+l]*small[j+k] + mu[j+k]*small[i+l])/4
        return high_coefficient*cross+single*axes+Q(517,10**6)*marked
    mat = [[entry(ij,kl) for kl in basis] for ij in basis]
    vec = solve_positive(mat,[Q(1)]*len(mat))
    fee = 1/sum(vec)
    coefficients = [fee*v for v in vec]
    assert sum(coefficients) == 1
    assert all(sum(a*b for a,b in zip(row,coefficients))==fee for row in mat)
    return basis,coefficients,fee,high_sup


if __name__ == "__main__":
    for d in (2,3,4,5,6,7,8,10,12):
        basis,coeff,fee,high_sup = optimal(d)
        print("total degree",2*d+4,"matrix order",len(basis),"bad mass",float(fee),
              "large-branch kernel sup",float(high_sup))
