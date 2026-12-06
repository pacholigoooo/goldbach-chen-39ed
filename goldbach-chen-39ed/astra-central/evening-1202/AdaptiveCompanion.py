"""Outward Buchstab stopping bounds for both actual high-factor companions."""

import argparse
from fractions import Fraction as Q
from math import factorial

import numpy as np

from OrderedCompanionCertificate import (
    BUCH, D, GRID, UNITS as PROB_UNITS, logmass, product_cdf, residual_tail,
    tail_multiplier,
)

SCALE = 10**7


def ceiling(x, y):
    return -((-x)//y)


def integrate_prefix(bounds, logs, k):
    """Integrate k-1 ordered initial labels inside all lower cells, including ties."""
    if k == 1:
        return Q(2*sum(int(bounds[j,j])*logs[j] for j in range(min(bounds.shape))), SCALE**2)
    total = 0
    for j in range(1,min(bounds.shape)):
        values = bounds[j:,j]
        if not values.any():
            continue
        angular = logs[:j]
        width = ((sum(angular)**(k-1)).bit_length()+8)//8
        degree_count = min((k-1)*(j-1)+1,len(values))
        base = int.from_bytes(b''.join(int(x).to_bytes(width,'little') for x in angular),'little')
        packed = pow(base,k-1,1 << (8*width*degree_count))
        data = packed.to_bytes(width*degree_count,'little')
        integral = sum(int(values[i])*int.from_bytes(data[i*width:(i+1)*width],'little')
                       for i in np.flatnonzero(values[:degree_count]))
        total += integral*logs[j]
    return Q(2*total, SCALE**(k+1)*factorial(k-1))


def adaptive(a, c, L, cap, step=2, prob_step=2, last_y=1500, start=1):
    """Start at a bad companion and let each smallest-prefix box choose a bound."""
    A,C,H = [int(t*GRID) for t in (a,c,L)]
    assert all(Q(x,GRID)==t for x,t in zip((A,C,H),(a,c,L)))
    inv = (SCALE*tail_multiplier(a,c,c,D)/2).__floor__()
    last = (last_y-C)//step
    ylo = np.arange(C,C+last*step,step,dtype=np.int64)
    logs = [logmass(int(y),int(y)+step)//(PROB_UNITS//SCALE) for y in ylo]
    # All active finishing bounds use the same mixed Selberg table for a given y.
    weak = [product_cdf(A,int(y)+step,C,prob_step)//(PROB_UNITS//SCALE) for y in ylo]
    strong = [product_cdf(H,int(y)+step,C,prob_step)//(PROB_UNITS//SCALE) for y in ylo]
    level = int(D*GRID)
    child = None
    assert 1<=start<=cap
    for k in range(cap,start-1,-1):
        nu = cap+1-k
        tail = np.array(residual_tail(nu, GRID//C+2),dtype=np.int64)//(PROB_UNITS//SCALE)
        count = (level-k*C)//step+1
        indices = np.arange(count,dtype=np.int64)
        slow = k*C+indices*step
        shigh = slow+k*step
        budget_index = (level-shigh)//(2*prob_step)-3
        next_level = np.zeros((count,last),dtype=np.int64)
        continuation = np.zeros(count,dtype=np.int64)
        for j in range(last-1,-1,-1):
            low_y = int(ylo[j])
            high_y = low_y+step
            # The smallest remaining prime is at least the actual last one.
            # For a uniform lower bound retain only genuinely higher next cells.
            ell = j+1
            if child is not None and ell<last and ell<child.shape[0]:
                size = min(count,child.shape[0]-ell)
                continuation[:size] += child[ell:ell+size,ell]*logs[ell]//SCALE
            valid = (shigh+nu*high_y<GRID)&(budget_index>=0)&(indices>=j)
            # Only states with S indices at least the final individual index occur.
            weak_hit = weak[j][np.clip(budget_index,0,len(weak[j])-1)]
            strong_hit = strong[j][np.clip(budget_index,0,len(strong[j])-1)]
            valid &= (weak_hit>=SCALE//10000)&(strong_hit>=SCALE//10000)
            w = ceiling(SCALE**2,np.maximum(weak_hit,SCALE//10000))
            h = ceiling(SCALE**2,np.maximum(strong_hit,SCALE//10000))
            front = ceiling(C*(w+ceiling(A*h,H)),2*low_y)
            residual = np.maximum(0,(GRID-shigh)*BUCH//high_y)
            back = (inv*tail[residual]//SCALE)*GRID//(GRID-slow)
            direct = np.where(valid,np.maximum(0,back-front),0)
            next_level[:,j] = np.maximum(direct,continuation)
        child = next_level
    return integrate_prefix(child,logs,start)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--a',type=Q,required=True)
    cli.add_argument('--c',type=Q,required=True)
    cli.add_argument('--L',type=Q,required=True)
    cli.add_argument('--cap',type=int,required=True)
    cli.add_argument('--step',type=int,default=2)
    cli.add_argument('--prob-step',type=int,default=2)
    cli.add_argument('--last-y',type=int,default=1500)
    cli.add_argument('--start',type=int,default=1)
    cli.add_argument('--min-gain',type=Q)
    args=cli.parse_args()
    value=adaptive(args.a,args.c,args.L,args.cap,args.step,args.prob_step,args.last_y,args.start)
    print('adaptive companion saving numerator over 10^12', (value*10**12).__floor__(),
          float(value),flush=True)
    if args.min_gain is not None:
        assert value>args.min_gain
