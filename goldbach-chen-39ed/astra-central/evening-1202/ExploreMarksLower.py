"""Floating search for reducing the P11 score's forward mark and exact debts."""

from fractions import Fraction as Q
import argparse
import numpy as np

from MixedBuchstabCertificate import certify,UNIT
from ExploreLowerCap import D,E


def hist(a,bins,n):
    last=len(bins)-1
    def cell(x):
        return np.minimum(last,np.searchsorted(bins,x,side='right')-1)
    t=np.zeros((last+1,)*4)
    delta=(1/3-a)/n
    for x in np.arange(a+delta/2,1/3,delta):
        y=np.arange(x+delta/2,(1-x)/2,delta)
        z=1-x-y
        np.add.at(t,(cell(x),cell(y),cell(z),last),delta**2/(x*y*z))
    for x in np.arange(a+delta/2,.25,delta):
        for y in np.arange(x+delta/2,(1-x)/3,delta):
            z=np.arange(y+delta/2,(1-x-y)/2,delta)
            w=1-x-y-z
            np.add.at(t,(cell(x),cell(y),cell(z),cell(w)),delta**3/(x*y*z*w))
    inds=np.array(np.nonzero(t)).T
    data=np.zeros((len(inds),last))
    for i,seq in enumerate(inds):
        for j in seq:
            if j<last:
                data[i,j]+=1
    return data,t[tuple(inds.T)]


def optimize(aq,cq,Lq,n):
    a,c,L=map(float,(aq,cq,Lq))
    assert 2*a+3*L>1 and 4*L>1
    vals=sorted({a,L,*[x for x in (.102,.115,.130,.145,.160,.178,.195,.214,.232,.25,.266,
                        .281,.293,.308,.324,.342,.362,.382,.410) if x>a and abs(x-L)>.0005]})
    bins=np.array(vals)
    grid=10000
    U,_=certify(cq,grid,Q(24999,50000),aq)
    linear=[]
    for lo,hi in zip(bins,bins[1:]):
        j=np.arange(round(lo*grid),round(hi*grid))
        k=int(D*grid)-j-1
        linear.append(sum(U[k]/UNIT*np.log1p(1/j)))
    linear=np.array(linear)
    old=(bins[:-1]<L).astype(float)/2
    low=old*2/3
    data,mass=hist(a,bins,n)
    reverse=2*E*a/(D-4*c)*mass
    def cost(w):
        return w@linear+reverse@np.maximum(0,1-data@w)
    w=old.copy()
    spec=np.linalg.norm((data.T*reverse)@data,2)
    for width,count in [(.03,150),(.006,300),(.0012,550),(.0002,700)]:
        lr=width/spec
        v=w.copy()
        for i in range(count):
            gradient = linear-data.T@(reverse*np.clip((1-data@v)/width+.5,0,1))
            new=np.clip(v-lr*gradient,low,1)
            v=new+(new-w)*i/(i+3)
            w=new
    print('gain before paying any change in bad tail',cost(old)-cost(w),flush=True)
    print('weights',[(round(p,4),round(r,4)) for p,r in zip(bins,w)],flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ('a','c','L'):
        cli.add_argument('--'+arg,type=Q,required=True)
    cli.add_argument('--n',type=int,default=180)
    v=cli.parse_args()
    optimize(v.a,v.c,v.L,v.n)
