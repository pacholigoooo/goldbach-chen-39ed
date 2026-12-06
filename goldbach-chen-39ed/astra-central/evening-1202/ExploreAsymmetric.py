"""Coarse floating parameter search for preassigned companion caps."""

import argparse
from fractions import Fraction as Q

import numpy as np

from ExploreLowerCap import D, UNIT, ordinary, tail
from MixedBuchstabCertificate import certify
from OrderedCompanionCertificate import tail_multiplier


def search(c1,c2,cap,other_cap,grid):
    aq=[Q(i,1000) for i in range(80,109)]
    keep={int(a*grid):None for a in aq}
    level=Q(24999,50000)
    certify(c1,grid,level,max(aq),keep=keep,other_c=c2)
    mean=(c1+c2)/2
    tails=tail(float(c1),cap),tail(float(c2),other_cap)
    best=None
    for a in aq:
        ai=int(a*grid)
        upper,lower=keep[ai]
        base=lower[int(D*grid)]/UNIT
        bad=sum(t*float(tail_multiplier(a,own,other,level))/2
                for t,own,other in zip(tails,(c1,c2),(c2,c1)))
        ix=np.arange(ai,int(.324*grid))
        debit=np.r_[0,np.cumsum(upper[int(D*grid)-ix-1]/(2*UNIT)*np.log1p(1/ix))]
        for h in range(275,324):
            L=h/1000
            marks=debit[h*grid//1000-ai]
            net=ordinary(float(a),float(mean),L,base,marks,bad,.49999)
            if best is None or net>best[0]:
                best=net,float(a),L,base,marks,bad
    print('c1 c2 caps ordinary search',float(c1),float(c2),cap,other_cap,
          'score a L base marks tails',*(round(x,7) for x in best),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--c1',type=Q,nargs='+',required=True)
    p.add_argument('--c2',type=Q,required=True)
    p.add_argument('--cap',type=int,required=True)
    p.add_argument('--other',type=int,required=True)
    p.add_argument('--grid',type=int,default=2000)
    v=p.parse_args()
    for c in v.c1:
        search(c,v.c2,v.cap,v.other,v.grid)
