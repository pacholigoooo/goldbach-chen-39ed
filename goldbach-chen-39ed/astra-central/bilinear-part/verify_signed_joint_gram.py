"""Exact same-total-degree signed minorant against the genuine switched fees."""
from fractions import Fraction as Q
from math import comb, factorial

from verify_joint_gram import solve_positive


def mu(index):
    return Q(2**index*factorial(index)**2, factorial(2*index+1))


def mark(power):
    lo,hi = Q(1,1000),Q(7,100)
    return 2**power*sum((-1)**r*comb(power,r)*(hi**(power+r)-lo**(power+r))/(power+r)
                        for r in range(power+1))


def optimal_signed(d):
    basis = [(i,j) for i in range(d+1) for j in range(i,d+1-i)]
    A = [mu(i) for i in range(2*d+3)]
    M = [None]+[mark(i) for i in range(1,2*d+3)]
    S = [A[i]-2*A[i+1] for i in range(2*d+2)]
    evaluation = sum(Q(4*i+1,2)*Q(comb(2*i,i),4**i)**2 for i in range(d+1))
    def term(i,j):
        small = A[i+1]*M[j+1] + (A[i]-3*A[i+1])*M[j+2]
        high = evaluation*A[i]*A[j]/2
        return Q(299,10**6)*(S[i]+S[j])+Q(517,10**6)*small+Q(336,10**6)*high
    def entry(a,b):
        i,j = a
        k,l = b
        return (term(i+k,j+l)+term(j+l,i+k)+term(i+l,j+k)+term(j+k,i+l))/4
    mat = [[entry(i,j) for j in basis] for i in basis]
    vec = solve_positive(mat,[Q(1)]*len(basis))
    fee = 1/sum(vec)
    coeff = [fee*v for v in vec]
    assert sum(coeff) == 1
    assert all(sum(a*b for a,b in zip(row,coeff)) == fee for row in mat)
    return basis,coeff,fee


if __name__ == "__main__":
    for degree in (0,2,3,4,5,6,8,10,12):
        basis,coeff,fee = optimal_signed(degree)
        print("signed total degree",2*degree+4,"matrix order",len(basis),
              "negative mass",float(fee))
