"""Exact outward price for a marked rank-k pair or triple. Standard library."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, factorial, floor


S = 10**12
AS = 10**6
D = Q(".4993")


def multiply(p, q, limit):
    if not p or not q:
        return []
    return [sum(p[j]*q[i-j] for j in range(max(0,i+1-len(q)),min(i+1,len(p))))
            for i in range(min(limit,len(p)+len(q)-2)+1)]


def angular(c, z, k, power, grid):
    cg, zg = int(c*grid), int(z*grid)
    assert cg==c*grid and zg==z*grid and k*z>1
    n = grid-k*cg
    width = zg-cg
    inv = [ceil(Q(AS*grid,cg+j)) for j in range(n+1)]
    short, long = inv[:width],inv[width:]
    small, large=[[1]],[[1]]
    for _ in range(k):
        small.append(multiply(short,small[-1],n))
        large.append(multiply(long,large[-1],n))
    total = 0
    for b in range(1,k):
        vol = sum((-1)**v*comb(k,v)*(b-v)**(k-1) for v in range(b+1))
        for j in range(k+1):
            nn = n-b-(k-j)*width
            for h in range(max(0,nn+1-len(large[k-j])),min(nn+1,len(small[j]))):
                # In this cell sum of ALL k fractional remainders is b.
                rem = min(j,b)
                W = max(k*zg-grid,j*width-h-rem)
                assert W>0
                numer = comb(k,j)*small[j][h]*large[k-j][nn-h]*vol*grid**power
                total += (numer+W**power-1)//W**power
    return Q(total,AS**k*grid**(k-1)*factorial(k-1)*factorial(k))


@cache
def cap(a):
    assert 0<a<4
    n=50
    i1=i2=Q(0)
    if a>1:
        for j in range(n):
            l,r = 1+(a-1)*j/n,1+(a-1)*(j+1)/n
            # 1/t is convex; use the chord on each interval.
            mass=((a-l)**4-(a-r)**4)/4
            first=(a-l)*mass-((a-l)**5-(a-r)**5)/5
            i1 += mass/l-first/(l*r)
    if a>2:
        for j in range(n):
            l,r = 2+(a-2)*j/n,2+(a-2)*(j+1)/n
            i2+=((a-l)**4-(a-r)**4)*(l-2)/r**2
    den=a**3-2*i1+2*i2-Q(4,3)*max(0,a-3)**6/120
    return ceil(S*Q("33.90")/den)


def kernel(c,z,power,grid):
    dx=(z-c)/grid
    w=[ceil(S*dx*(z/(c+i*dx)-1)) for i in range(grid)]
    if power==1:
        return Q(sum(v*cap((D-c-(i+1)*dx)/(2*c)) for i,v in enumerate(w)),S**2)
    prices=[cap((D-2*c-i*dx)/(2*c)) for i in range(2*grid+1)]
    return Q(sum(v*t*prices[i+j+2] for i,v in enumerate(w)
                 for j,t in enumerate(w)),S**3)


def pair_floor(c):
    from CheckIndependentResidualCost import angle
    e=Q(1,5)
    dx=(e-c)/100
    cost=Q(0)
    for i in range(100):
        a=(Q(1,2)-c-i*dx)/(2*c)
        assert 1<a<4
        integral=Q(0)
        for j in range(100):
            lo,hi=1+(a-1)*j/100,1+(a-1)*(j+1)/100
            integral+=((a-lo)**4-(a-hi)**4)/(4*hi)
        denom=a**3-2*integral+2*max(0,a-2)**5/20
        cost+=dx*(e/(c+(i+1)*dx)-1)*Q("33.89")/(denom*4*(e-c))
    scale=((Q(".9999")-5*c)/(1-5*c))**4
    return cost*angle(5,False,c)*scale


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--cut",type=Q,default=Q(".066"))
    p.add_argument("--rank",type=int,default=5)
    p.add_argument("--mark",type=Q,default=Q(".215"))
    p.add_argument("--power",type=int,choices=(1,2),default=1)
    p.add_argument("--angle-grid",type=int,default=2000)
    p.add_argument("--tag-grid",type=int,default=600)
    p.add_argument("--pair-floor",action="store_true")
    a=p.parse_args()
    angle=angular(a.cut,a.mark,a.rank,a.power,a.angle_grid)
    tags=kernel(a.cut,a.mark,a.power,a.tag_grid)
    # Full short-mark weight only increases when X/s shrinks the angle scale.
    fee=angle*tags*Q("1.0002")
    print("angle, tag integral, fee (upper units 1e-9)",
          *[ceil(x*10**9) for x in (angle,tags,fee)])
    if a.pair_floor:
        assert a.rank==5 and a.cut in (Q(".066"),Q(".068"))
        print("all-cuts one-pair method floor (lower units 1e-9)",
              floor(pair_floor(a.cut)*10**9))
