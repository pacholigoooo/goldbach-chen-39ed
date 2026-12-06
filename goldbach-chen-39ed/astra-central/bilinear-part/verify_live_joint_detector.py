"""Finite true-left physical-window audit of the diagonal Λ₂ detector."""
from collections import Counter
from math import isqrt, log

from verify_reduced_modes import factor_list, primes_upto
from verify_joint_gram import optimal
from verify_signed_joint_gram import optimal_signed


def x_value(factors):
    if len(factors) == 1:
        return 1.0
    if len(factors) == 2:
        lr, ls = map(log, factors)
        return 2*lr*ls/(lr+ls)**2
    return 0.0


def cheb_values(value, degree):
    values = [1.0, value]
    while len(values) <= degree:
        values.append(2*value*values[-1]-values[-2])
    return values


def diagonal_square(x, y, degree):
    if x == 0 or y == 0:
        return 0.0
    if x == 1 and y == 1:
        return 1.0
    scale = cheb_values(3.0, degree)
    a = [v/c for v,c in zip(cheb_values(4*x-1,degree),scale)]
    b = [v/c for v,c in zip(cheb_values(4*y-1,degree),scale)]
    upper = sum(a[i]*b[degree-i] for i in range(degree+1))
    lower = sum(a[i]*b[degree-1-i] for i in range(degree))
    return (x*y*(upper-lower))**2


def symmetric_value(x, y, basis, coefficients):
    return sum(float(a)*(x**i*y**j+x**j*y**i)/2
               for (i,j),a in zip(basis,coefficients))


def verify():
    X = 30_000_000
    primes = primes_upto(isqrt(2*X)+1)
    lo,hi = 5*X//6,7*X//8
    start = lo+1+(347-lo-1)%1050
    right = []
    for q in range(start,hi+1,1050):
        t,u,v = q+6,(q+8)//5,q+2
        fs = [factor_list(m,primes) for m in (q,t,u,v)]
        if len(fs[0]) != 1 or len(fs[3]) > 2 or min(fs[3]) <= X**.104:
            continue
        if len(set(sum(fs,[]))) != len(sum(fs,[])):
            continue
        right.append((q,fs))
    start_n = X+X//2+1
    start_n += (64-start_n)%1050
    cases = Counter()
    false_mass = 0.
    positive_gram_false = 0.
    signed_gram_loss = 0.
    pos_basis,pos_coefs,_,_ = optimal(4)
    neg_basis,neg_coefs,_ = optimal_signed(4)
    true_mass = 0.
    valid_rows = set()
    first = None
    for n in range(start_n,start_n+120*1050,1050):
        assert X+X//2 < n <= 2*X and n%30 == 4
        for q,fs in right:
            p = n-q
            left = [factor_list(m,primes) for m in (p,p+2)]
            if len(left[0]) != 1 or len(left[1]) > 2:
                continue
            all_factors = sum(fs,[])+sum(left,[])+[5]
            if len(set(all_factors)) != len(all_factors):
                continue
            tx,uy = x_value(fs[1]),x_value(fs[2])
            val = diagonal_square(tx,uy,6)
            label = tuple(min(3,len(fac)) for fac in (fs[1],fs[2]))
            cases[label] += 1
            if label == (1,1):
                assert val == 1
                true_mass += log(q)
                valid_rows.add(n)
                if first is None:
                    first = (n,p,q,fs,left)
            else:
                assert 0 <= val < 1
                false_mass += log(q)*val
                positive_r = symmetric_value(tx,uy,pos_basis,pos_coefs)
                negative_r = symmetric_value(tx,uy,neg_basis,neg_coefs)
                negative = tx*uy*(3*tx*uy-tx-uy)*negative_r**2
                assert negative <= 0
                positive_gram_false += log(q)*(tx*uy*positive_r)**2
                signed_gram_loss -= log(q)*negative
    assert first is not None and false_mass > 0
    print("X, wheel, right stock, sampled rows",X,347,len(right),120)
    print("true Chen left and six-form squarefree case counts",sorted(cases.items()))
    print("sampled targets with at least one actual witness",len(valid_rows))
    print("normalized-detection valid weighted mass",true_mass,"false weighted mass",false_mass)
    print("degree-12 optimized positive false mass and signed negative loss",
          positive_gram_false,signed_gram_loss)
    print("first physical witness (n,p,q,right q,t,u,v factors,left p,p+2 factors)",first)
    print("finite factorization check only; no asymptotic threshold asserted")


if __name__ == "__main__":
    verify()
