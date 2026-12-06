from argparse import ArgumentParser
from math import factorial
import numpy as np
from Chen39OptimizeSegmented import radical_inverse


def gain_at(d, radius=.24999, margin=.0005):
    """Explore single/piled Selberg shells; rigorous certificate is separate."""
    inc = np.zeros_like(d)
    step=.00025
    for i in range(1,100):
        delta=2*i*step
        low=np.maximum.reduce((6*i*step-d, 2*i*step+d, np.full_like(d,i*step+margin)))+margin
        high=.10-1.4*delta-margin
        lam=np.maximum(0.,np.minimum(1.,np.log(high/low)))
        inc+=step*lam*(1.-.5*lam)
    return inc/(radius+inc)


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('etas',type=float,nargs='+')
    ap.add_argument('--g',type=float,default=.234)
    ap.add_argument('--size',type=int,default=524288)
    args=ap.parse_args()
    inds=np.arange(1,args.size+1)
    uniforms=np.array([radical_inverse(inds,b) for b in (2,3,5,7)]).T
    for eta in args.etas:
        total=0.
        mark=.5*np.log(args.g*(.49998-eta)/(eta*(.49998-args.g)))
        base=np.log(.49998/eta-1.)-mark
        for k in range(3,6):
            side=1-k*eta
            if side<=0: continue
            sorted_u=np.sort(uniforms[:,:k-1],axis=1)
            xs=eta+side*np.diff(sorted_u,axis=1,prepend=0.,append=1.)
            weight=np.maximum(0.,1.-.5*(xs<=args.g).sum(axis=1))/np.prod(xs,axis=1)
            base-=weight.mean()*side**(k-1)/(factorial(k)*factorial(k-1))
            d=np.full(len(inds),.5)
            for mask in range(1,2**(k-1)):
                take=[i for i in range(k) if (mask>>i)&1]
                d=np.minimum(d,np.abs(.5-xs[:,take].sum(axis=1)))
            gain=gain_at(d)
            saving=(weight*gain).mean()*side**(k-1)/(factorial(k)*factorial(k-1))
            total+=saving
            print('eta',eta,'rank',k,'saving',round(saving,9))
        print('eta',eta,'base',round(base,8),'total',round(total,8),'new',round(base+total,8),flush=True)
