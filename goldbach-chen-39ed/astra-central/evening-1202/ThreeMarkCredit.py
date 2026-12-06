"""Recover the positive mass of the third and subsequent real t marks."""

import argparse
from fractions import Fraction as Q

import numpy as np
from MixedBuchstabCertificate import UNIT,certify,log_interval


def credit(a,c,L,step=5,grid=10000):
    first,stop = int(a*grid),int(L*grid)
    assert Q(first,grid)==a and Q(stop,grid)==L
    level=int(Q(24999,50000)*grid)
    cuts=list(range(first,stop,step))+[stop]
    needed={j:None for j in cuts[1:] if level-4*j-first>=0}
    if not needed:
        return Q(0)
    lim=max(needed)
    certify(c,grid,Q(24999,50000),Q(lim,grid),keep=needed)
    sc=10**8
    logs=np.array([(sc*log_interval(Q(hi,lo),terms=5)[0]).__floor__()
                   for lo,hi in zip(cuts,cuts[1:])],dtype=np.int64)
    highs=np.array(cuts[1:],dtype=np.int64)
    total=0
    for j,y in enumerate(highs):
        if y not in needed:
            continue
        lower=needed[int(y)][1]
        for i in range(j):
            x=highs[i]
            z=highs[j+1:]
            # Distinct cells fix the required order and retain a subregion.
            resid=level-x-y-z
            keep=resid>=0
            if np.any(keep):
                # Lower is in current cutoff units. The t Euler ratio is a/y.
                subtotal=int(np.sum((lower[resid[keep]]*first//y)*logs[j+1:][keep]))
                total+=int(logs[i])*int(logs[j])*subtotal
    return Q(total,2*UNIT*sc**3)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--a',nargs='+',type=Q,required=True)
    p.add_argument('--c',type=Q,required=True)
    p.add_argument('--L',type=Q,required=True)
    p.add_argument('--step',type=int,default=5)
    v=p.parse_args()
    for a in v.a:
        val=credit(a,v.c,v.L,v.step)
        print('a,c,L,third-mark lower, floor numerator over 10^12',float(a),float(v.c),
              float(v.L),float(val),(val*10**12).__floor__(),flush=True)
