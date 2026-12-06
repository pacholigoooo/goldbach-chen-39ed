"""Outward constants for fixed genuine right shifts in short target intervals."""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys

import numpy as np

from CheckChen39LargeSimplex import divisor_score, log_bounds, simplex_bound

sys.path.insert(0,str(Path(__file__).resolve().parent / "astra-central" / "evening-1202"))
from MixedBuchstabCertificate import INIT, MESH, TIGHT_EULER_HI, linear_table


def richert_upper(s,t,cells=2048):
    """I(s,t) = integral F(s(1-u)) (1/u - 1/t) on [1/s,t]."""
    _, F = linear_table()
    start = 1/s
    split = max(start,1-3/s)
    assert start < t < 1 and split < t
    total = Q(0)
    for i in range(cells):
        lo = start+(split-start)*i/cells
        hi = start+(split-start)*(i+1)/cells
        if hi == lo:
            continue
        index = (s*(1-hi)*MESH).__floor__()
        total += Q(int(F[index]),INIT)*(hi-lo)*(1/lo-1/t)
    # Below sieve depth 3 the kernel is exactly a rational function times 2 exp(gamma).
    tail = log_bounds(t/split)[1]-(1/t-1)*log_bounds((1-split)/(1-t))[0]
    return total + (2*TIGHT_EULER_HI/s)*tail


def richert_cert(theta,rank,level,s,t):
    assert Q(3,5)<theta<1 and 0<level<theta-Q(1,2)
    f,_ = linear_table()
    base = Q(int(f[(s*MESH).__floor__()]),INIT)
    marked = richert_upper(s,t)
    denominator = rank+1-1/(level*t)
    assert denominator > 0
    margin = base-marked/denominator
    assert margin>0
    print('one',theta,'P',rank,'eta',float(level/s),'margin >',float(margin),flush=True)


def explore():
    f,F = (row/INIT for row in linear_table())
    u = (np.arange(10000)+.5)/10000
    best = {r:(-1,) for r in range(3,12)}
    for s in np.arange(3.3,8.01,.02):
        mask = u >= 1/s
        v = u[mask]
        idx = np.maximum(1,((1-v)*s*MESH).astype(int))
        w = F[idx]
        first,second = np.cumsum(w/v)/10000,np.cumsum(w)/10000
        for t in np.arange(.90,1,.0005):
            j = np.searchsorted(v,t)-1
            I = first[j]-second[j]/t
            for r in best:
                a=t*(r+1-I/f[round(s*MESH)])
                if a>best[r][0]: best[r]=(a,s,t)
    for r,(a,s,t) in best.items():
        print('explore',r,'theta',.5+1/a,'s,t',s,t)


def pool_cert(theta,k,M,radius,width,extension,order,v,hits,face=False):
    assert 2*radius < theta-Q(1,2)
    assert Q(1,2)+Q(3,2)*radius*(1+extension)<theta
    assert 2*radius*(1+extension+width/3)<Q(2,3)
    assert 4*radius<theta and Q(1,2)<theta
    fee_width = extension+(1-width)*M/k if face else extension
    margin = divisor_score(k,M,radius,width,fee_width,order,v,hits)
    assert margin>0
    print('pool',theta,'hits',hits,'squarefree cap',v-1,'margin >',float(margin),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--explore',action='store_true')
    if parser.parse_args().explore:
        explore()
        return
    M = simplex_bound(380000,Q('.0762'),Q('.0730'),Q('.099'))
    assert M > Q('10.175')
    for theta,r,e,a,o,v,h in [('.70','.09999','.0072','.3331',309,39,2),
                              ('.90','.19999','.0072','.3331',309,37,3)]:
        pool_cert(Q(theta),380000,Q('10.175'),Q(r),Q(e),Q(a),o,v,h)
    pool_cert(Q('.982'),310000,Q('9.97'),Q('.2409'),Q('.085'),Q('.333'),279,29,3)
    pool_cert(Q('.9972'),256,Q('4.78'),Q('.24859'),Q('.077'),Q('.315'),9,19,2,face=True)
    for theta,rank,level,s,t in [('.8536',3,'.35355','5.14','.986'),
                                  ('.762',4,'.26195','5.18','.997'),
                                  ('.708',5,'.20795','5.18','.999'),
                                  ('.6722',6,'.17215','5.18','.999'),
                                  ('.647',7,'.14695','5.18','.999'),
                                  ('.6282',8,'.12815','5.18','.999'),
                                  ('.6138',9,'.11375','5.18','.999'),
                                  ('.6022',10,'.10215','5.18','.999'),
                                  ('.60001',11,'.0999','5.18','.999')]:
        richert_cert(Q(theta),rank,Q(level),Q(s),Q(t))


if __name__=='__main__':
    main()
