"""Outward gain from keeping q prime and exposing the first k companion primes."""

import argparse
from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"weight-part"))
from Chen39CompanionInverseCertificate import tail_multiplier
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI,log_interval
from Chen39DHRLayeredCertificate import OUTPUT_SCALE,RHO_MESH,dickman_lower

GRID=10000
UNITS=10**9
BUCH=200
D=Q(24999,50000)


@cache
def residual_tail(order,end):
    """Lower y*omega_{>=order}(y), over a grid with step 1/BUCH."""
    # Index u below 1 has no remainder. At u>=1 one prime contributes 1.
    limit=(end+1)*BUCH
    first=[0]*BUCH+[UNITS]*(limit+1-BUCH)
    for i in range(2*BUCH+1,limit+1):
        first[i]=first[i-1]+first[i-BUCH-1]//(i-BUCH)
    for _ in range(2,order+1):
        nxt=[0]*(limit+1)
        for i in range(2*BUCH+1,limit+1):
            nxt[i]=nxt[i-1]+first[i-BUCH-1]//(i-BUCH)
        first=nxt
    return first


@cache
def dickman_cells(scale,step):
    # y*D takes values in [j*step,(j+1)*step]/GRID. Probabilities are
    # rounded down. Mass beyond the tabulated density is simply omitted.
    rho,_=dickman_lower()
    count=min(GRID//(4*step)+1,(len(rho)-1)*scale//(step*RHO_MESH))
    v=[]
    for j in range(count):
        i=-(-((j+1)*step*RHO_MESH)//scale)
        x=Q(step*int(rho[i])*UNITS,scale*OUTPUT_SCALE)/TIGHT_EULER_HI
        v.append(x.__floor__())
    a=np.array(v,dtype=np.int64)
    assert a.sum()<=UNITS
    return a


@cache
def product_cdf(A,Y,C,step):
    x,y,z=(dickman_cells(t,step) for t in (A,Y,C))
    # Both convolution stages have entries and total mass <= UNITS; all
    # inner products are bounded by UNITS^2 < 2^63.
    pairs=np.convolve(x,z)//UNITS
    triple=np.convolve(pairs,y)//UNITS
    assert triple.sum()<=UNITS
    return np.cumsum(triple)


@cache
def logmass(lo,hi):
    return (UNITS*log_interval(Q(hi,lo),terms=6)[0]).__floor__()


def gain(a,c,L,caps,k,ys=4,xs=2,ps=3,region=None,other_c=None):
    other_c=c if other_c is None else other_c
    assert all((v*GRID).denominator==1 for v in (a,c,L,other_c))
    A,C,mark=[int(v*GRID) for v in (a,c,L)]
    other=int(other_c*GRID)
    K=tail_multiplier(a,c,other_c,D)/2
    inv=(K*UNITS).__floor__()
    order=caps+1-k
    assert order>=1
    B=residual_tail(order,GRID//C+2)
    total=0
    # Leave the uncovered y strip and each group of other labels in (lo,hi]
    # out of all gains. Every retained subbox belongs to the stated prefix.
    for lo in range(C+ys,1400,ys):
        hi=lo+ys
        angular=[logmass(x,min(x+xs,lo)) for x in range(C,lo,xs)]
        if not angular:
            continue
        width=((sum(angular)**(k-1)).bit_length()+8)//8
        packed=int.from_bytes(b''.join(v.to_bytes(width,'little') for v in angular),'little')**(k-1)
        degree_count=(k-1)*(len(angular)-1)+1
        payload=packed.to_bytes(width*degree_count,'little')
        weak=product_cdf(A,hi,other,ps)
        strong=product_cdf(mark,hi,other,ps)
        ygain=0
        for degree in range(degree_count):
            Slo=lo+(k-1)*C+degree*xs
            Shi=hi+(k-1)*C+(degree+k-1)*xs
            if int(D*GRID)-Shi<6*ps:
                break
            angular_mass=int.from_bytes(payload[degree*width:(degree+1)*width],'little')
            if region is not None and not region(Slo,Shi,lo,hi):
                continue
            # If [Slo,Shi] and the y box are admissible, the remaining
            # cofactor size (1-S) never overlaps the selected prime labels.
            if Shi+order*hi>=GRID:
                continue
            rr=(int(D*GRID)-Shi)//(2*ps)-3
            if rr<0:
                continue
            pw=int(weak[min(rr,len(weak)-1)])
            pl=int(strong[min(rr,len(strong)-1)])
            if not pw or not pl:
                continue
            u=(GRID-Shi)*BUCH//hi
            back=inv*B[u]*GRID//((GRID-Slo)*UNITS)
            # A lower bound for p gives UNIT/p as an upper for the normalized
            # forward sieve. Use the two pointwise H branches on this same prefix.
            front=-(-(C*UNITS**2*(mark*pl+A*pw))//(2*lo*mark*pw*pl))
            ygain+=angular_mass*max(0,back-front)
        total+=ygain*logmass(lo,hi)
    denominator=UNITS**(k+1)*factorial(k-1)
    # Return twice the single marked companion saving. Two unequal branches
    # are combined by taking the half-sum of their own outputs.
    return Q(2*total,denominator)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--a',type=Q,default=Q(105,1000))
    cli.add_argument('--c',type=Q,default=Q(33,10000))
    cli.add_argument('--L',type=Q,default=Q(29,100))
    cli.add_argument('--cap',type=int,default=12)
    cli.add_argument('--k',type=int,default=9)
    cli.add_argument('--prefix-mesh',type=int,default=2)
    cli.add_argument('--outer-mesh',type=int,default=4)
    cli.add_argument('--probability-mesh',type=int,default=3)
    cli.add_argument('--min-gain',type=Q)
    cli.add_argument('--split',type=Q,help='Use order k up to this prefix sum, then order k+1 beyond it')
    args=cli.parse_args()
    common=(args.a,args.c,args.L,args.cap)
    opts=dict(ys=args.outer_mesh,xs=args.prefix_mesh,ps=args.probability_mesh)
    if args.split is None:
        value=gain(*common,args.k,**opts)
    else:
        cut=int(args.split*GRID)
        v1=gain(*common,args.k,**opts,region=lambda Sl,Sh,yl,yh:Sh<=cut)
        # At step k+1 the sum of the first k marks is S-y.
        v2=gain(*common,args.k+1,**opts,region=lambda Sl,Sh,yl,yh:Sl-yh>cut)
        print('two disjoint prefix gains',float(v1),float(v2))
        value=v1+v2
    print('certified decrease of the two bad-companion upper fees',float(value))
    print('outward lower bound, denominator 10^12',(value*10**12).__floor__())
    if args.min_gain is not None:
        assert value>args.min_gain
