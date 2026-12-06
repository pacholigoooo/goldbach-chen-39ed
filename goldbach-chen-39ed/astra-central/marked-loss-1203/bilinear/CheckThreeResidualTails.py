"""Integer cubature for switched k-prime tails and coupled rank-six markers."""
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, factorial


G = 1000
C = Q(3, 40)
D = Q(4993, 10000)
S = 10**12
ANGLE_SCALE = 10**6


def up(x):
    return ceil(x * S)


@cache
def cumulative(k, max_index):
    c0 = int(G*C)
    n = G-k*c0
    # Each a[j]/ANGLE_SCALE bounds 1/x on a lower-index grid cell.
    a = [ceil(Q(G*ANGLE_SCALE, c0+j)) for j in range(min(n,max_index)+1)]
    f = [1]
    for _ in range(k):
        g = [0]*(min(n,len(f)+len(a)-2)+1)
        for j, v in enumerate(a):
            for i, t in enumerate(f[:len(g)-j]):
                g[i+j] += v*t
        f = g
    num = 0
    for j in range(1,k):
        if 0 <= n-j < len(f):
            vol = sum((-1)**i*comb(k,i)*(j-i)**(k-1) for i in range(j+1))
            num += vol*f[n-j]
    return Q(num,ANGLE_SCALE**k * G**(k-1)*factorial(k-1)*factorial(k))


def weighted_angle(z, power):
    k = 6
    n = G-k*int(G*C)
    prev = total = 0
    for lo in range(0,n+1,10):
        acc = cumulative(k,min(n,lo+9))
        # Exact total log is 1 in the limiting angular integral.
        w = k*z-1 + max(Q(0),C+Q(lo,G)-z)
        total += (acc-prev)/w**power
        prev = acc
    return total


def price(t):
    a = (D-t)/(2*C)
    assert a > 0
    # q is prime: its divisor coordinate is open to the full Selberg radius.
    # Only the two remaining rough coordinates exclude prime exponents > C.
    integ = Q(0)
    if a>1:
        for j in range(50):
            l = 1+(a-1)*j/50
            r = 1+(a-1)*(j+1)/50
            integ += ((a-l)**4-(a-r)**4)/(4*l)
    den = a**3-2*integ
    assert den > 0
    # 6 exp(3 EulerGamma) < 33.91 (exp(EulerGamma) < 1.7811).
    # For a<=1, integ=0 and a^3 remains.
    return up(Q(3391,100)/den)


def marked_cost(z, power):
    n = 200
    dx = (z-C)/n
    w = [up(dx*(z/(C+i*dx)-1)) for i in range(n)]
    if power == 1:
        raw = sum(v*price(C+(i+1)*dx) for i,v in enumerate(w))
        return Q(raw,S**2)
    p = [price(2*C+i*dx) for i in range(2*n+1)]
    return Q(sum(a*b*p[i+j+2] for i,a in enumerate(w)
                 for j,b in enumerate(w)),S**3)


def main():
    angle = {k:cumulative(k,G) for k in range(6,14)}
    for k in angle:
        print("rank, angle upper at scale 10^15",k,ceil(angle[k]*10**15))
    wheel = Q(1002,1000)
    singleton = wheel*Q(price(0),S)
    base = 3*sum(angle[k] for k in range(7,14))*singleton
    print("all <=6; specified <=5 plus all <=6 (upper units 10^-9)",
          ceil(10**9*base),ceil(10**9*(base+angle[6]*singleton)))
    for power, zs in [(1,[".206",".212",".218",".24"]),(2,[".22",".225",".23"])]:
        results = []
        for val in zs:
            z=Q(val)
            angular=weighted_angle(z,power)
            tags=marked_cost(z,power)
            fee=wheel*angular*tags
            results.append(fee)
            print("markers, cut, weighted angle, tag kernel, fee (10^-9)",
                  power,z,*[ceil(v*10**9) for v in (angular,tags,fee)])
        total=base+(3 if power==1 else 1)*min(results)
        print("total including all <=6 (10^-9)", power, ceil(total*10**9))
        if power==1:
            pair=base+min(results)
            print("one prescribed pair contains a P5 (10^-9)",ceil(pair*10**9))
            assert pair < Q(48,1000)


if __name__=="__main__":
    main()
