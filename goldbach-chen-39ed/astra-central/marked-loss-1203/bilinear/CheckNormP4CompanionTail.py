"""Outward upper prices in the fixed -8 norm P4 unit. Python stdlib."""
from fractions import Fraction as Q
from math import ceil, factorial, isqrt, prod
import sys

N = 1600
SCALE = 10**18
eta = Q(sys.argv[1]) if len(sys.argv) > 1 else Q(".0000045")


def log_small(u):
    z = (u-1)/(u+1)
    return 2*sum(z**(2*i+1)/(2*i+1) for i in range(10)) + 2*z**21/(21*(1-z*z))


def log_up(u):
    power = 0
    while u > 2:
        u /= 2
        power += 1
    return power*log_small(Q(2)) + log_small(u)


def convolution(v, w):
    width = ((sum(v)*sum(w)).bit_length()+7)//8
    def pack(poly):
        return int.from_bytes(b"".join(x.to_bytes(width,"little") for x in poly),"little")
    product = pack(v)*pack(w)
    raw = (product % (1 << (8*N*width))).to_bytes(N*width,"little")
    return [(int.from_bytes(raw[i:i+width],"little")+SCALE-1)//SCALE
            for i in range(0,N*width,width)]


bins = [ceil(SCALE*log_up(Q(i+1)/max(Q(i),N*eta))) for i in range(N)]
poly = {1:bins}
for power in range(2,24):
    poly[power] = convolution(poly[power-1],bins)


def fee(axes, rank, j, cut, large_p5=False):
    cut = Q(cut)
    degree = axes*j
    assert degree < cut*rank
    total = Q(0)
    for i in range(ceil(N*cut)):
        upper = min(Q(i+degree,N),cut)
        radius = (Q(".98" if large_p5 else ".9997")-upper)/2
        c = min(Q(".020" if large_p5 else ".036"),radius/2)
        sq = c*(radius-c/2)**3
        den = isqrt((sq*SCALE**2).__floor__())
        price = Q(101*SCALE,100*den)
        prime_radius = (Q(".479")-upper)/2
        if large_p5 and prime_radius > Q(".0012"):
            cprime = min(Q(".020"),2*prime_radius/3)
            sqden = cprime*(prime_radius-cprime/2)**2/prime_radius
            denprime = isqrt((sqden*SCALE**2).__floor__())
            price = min(price,Q(67*SCALE,100*denprime))
        total += price*Q(poly[degree][i],SCALE)*(1-Q(i,N)/cut)
    return total*(3-axes)/(1-degree/(cut*rank))/prod(range(rank-j+1,rank+1))**axes


if eta == Q(".00055"):
    specs = [(1,16,8,".66"),(1,17,9,".68"),(1,18,10,".72"),
             (1,19,12,".78"),(1,20,13,".79"),(2,14,5,".85"),(2,15,5,".81")]
    for row in specs:
        cost = fee(*row,large_p5=True)
        print(row, "two orientations (one for joint):",ceil(cost*10**9),
              "single assigned:",ceil(cost*10**9/(3-row[0])))
    sys.exit(0)
if eta == Q(".0000045"):
    specs = [(1,30,18,".77"),(2,26,11,".93"),(1,31,19,".78"),(2,25,10,".91")]
else:
    specs = [(1,33,19,".76"),(2,28,11,".91"),(1,34,20,".76"),(2,27,11,".92")]
values = [ceil(fee(*row)*10**9) for row in specs]
print(eta, specs, values, "pair fees in 1e-9:", values[0]+values[1],values[2]+values[3])
if eta == Q(".0000045"):
    assigned = [ceil(fee(1,r,j,a)*10**9/2)
                for r,j,a in ((29,17,".77"),(32,20,".79"))]
    print("assigned V<=28 and U<=31, total:", assigned, sum(assigned))
