"""Ordinary Buchstab upper sieve for the prime condition in a companion mother."""

import argparse
from fractions import Fraction as Q

from MixedBuchstabCertificate import UNIT,certify
from OrderedCompanionCertificate import D,tail_multiplier


def prime_coefficient(a,c,L,grid,top=Q(7,20)):
    ys=[Q(j,1000) for j in range(110,int(top*1000)+1,5)]
    best=[]
    for secondary in (a,L):
        keep={int(y*grid):None for y in ys}
        certify(secondary,grid,D,top,keep=keep,other_c=c)
        vals=[(c/y*a/secondary*Q(int(keep[int(y*grid)][0][int(D*grid)]),UNIT),y) for y in ys]
        best.append(min(vals))
    old=tail_multiplier(a,c,c,D)/2
    print('two uniform mixed inverse coefficients and q cutoffs',[(float(v),float(y)) for v,y in best])
    new=sum(v for v,y in best)/2
    print('old, new, difference',float(old),float(new),float(old-new),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for t in ('a','c','L'):
        p.add_argument('--'+t,type=Q,required=True)
    p.add_argument('--grid',type=int,default=2000)
    v=p.parse_args()
    prime_coefficient(v.a,v.c,v.L,v.grid)
