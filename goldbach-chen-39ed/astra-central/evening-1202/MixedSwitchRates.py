"""Factorable mixed Buchstab bounds on three-prime and prime-pair mothers."""

import argparse
from fractions import Fraction as Q
from functools import cache

import numpy as np

from FactorableSwitch import D,LOW,positive_level
from MixedBuchstabCertificate import UNIT,certify,up
from Chen39InteriorExcisionCertificate import TIGHT_EULER_LO,log_interval
from Chen39TripleSwitchLayers import layered_rate,parent_parameters


@cache
def rates(a,c,grid=10000,factorable=True):
    upper=Q(53,100) if factorable else D
    yfirst=(grid*Q(11,100)).__ceil__()
    ymax=(grid*Q(265,1000)).__floor__()
    keep={j:None for j in range(yfirst,ymax+1,5)}
    certify(c,grid,upper,Q(ymax,grid),factorable=factorable,keep=keep)
    tab=np.full(int(upper*grid)+1,10**14,dtype=np.int64)
    scale = int(a*grid)
    assert Q(scale,grid)==a
    for j,(u,_) in keep.items():
        np.minimum(tab,up(scale*u,j),out=tab)
    return tab


def mixed_rate(a,c,nlo,nhi,grid):
    ordinary=Q(int(rates(a,c,grid,False)[int(D*grid)]),UNIT)
    levels=positive_level(nlo,nhi)
    if levels is None:
        return ordinary
    idx=int((levels[0]-LOW)*grid)
    factored=Q(int(rates(a,c,grid,True)[idx]),UNIT)
    return min(ordinary,factored)


def mixed_savings(a,c,beta,L,grid=10000):
    """Extra over the already chosen ordinary, layered, and product upper fees."""
    from FactorableSwitch import rate as product_rate

    old=2*TIGHT_EULER_LO*a/(D-4*c)
    def better(nlo,nhi,previously_layered=True):
        previous=old
        if previously_layered:
            previous=min(previous,layered_rate(nlo,nhi,a,c,parent_parameters(retuned=True),
                         composite=True,continuous=True,retuned=True))
            product=product_rate(a,c,nlo,nhi)
            if product is not None:
                previous=min(previous,product)
        return max(Q(0),previous-mixed_rate(a,c,nlo,nhi,grid))

    terminal=Q(0)
    for j in range(32):
        lo=beta+(Q(1,2)-beta)*j/32
        hi=beta+(Q(1,2)-beta)*(j+1)/32
        if hi>lo:
            terminal+=better(1-hi,1-lo)*log_interval(hi*(1-lo)/(lo*(1-hi)))[0]

    triple=Q(0)
    n0=Q(40334,100000)
    for start,stop,bins,has_old in ((Q(1,3),n0,128,False),(n0,1-a-L,512,True)):
        for j in range(bins):
            lo=start+(stop-start)*j/bins
            hi=start+(stop-start)*(j+1)/bins
            xlo=max(a,1-2*lo)
            xhi=min(L,1-hi-L)
            if xlo<xhi:
                mass=(hi-lo)*log_interval(xhi*(1-lo-xlo)/(xlo*(1-lo-xhi)))[0]/(hi*(1-lo))
                triple+=better(max(lo,1-hi,Q(1,2)),max(hi,1-lo),has_old)*mass/2
    # Three unmarked factors are charged at full weight. Integrate over a
    # contained rectangle in every largest-factor cell.
    for j in range(128):
        lo=Q(1,3)+(1-2*L-Q(1,3))*j/128
        hi=Q(1,3)+(1-2*L-Q(1,3))*(j+1)/128
        xlo=max(L,1-2*lo)
        xhi=(1-hi)/2
        if xlo<xhi:
            mass=(hi-lo)*log_interval(xhi*(1-lo-xlo)/(xlo*(1-lo-xhi)))[0]/(hi*(1-lo))
            triple+=better(max(lo,1-hi,Q(1,2)),max(hi,1-lo),False)*mass
    return terminal,triple


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ('a','c','L','beta'):
        cli.add_argument('--'+k,type=Q,required=True)
    cli.add_argument('--grid',type=int,default=10000)
    cli.add_argument('--quick',action='store_true')
    v=cli.parse_args()
    print('old ordinary',float(2*TIGHT_EULER_LO*v.a/(D-4*v.c)),flush=True)
    for x in (Q(5,10),Q(51,100),Q(53,100),Q(55,100),Q(57,100),Q(59,100),Q(61,100)):
        print('exponent, certified upper',float(x),float(mixed_rate(v.a,v.c,x,x,v.grid)),flush=True)
    if not v.quick:
        term,triple=mixed_savings(v.a,v.c,v.beta,v.L,v.grid)
        print('extra mixed term,triple',float(term),float(triple),flush=True)
        print('joint outward extra, denominator 10^12',((term+triple)*10**12).__floor__())
