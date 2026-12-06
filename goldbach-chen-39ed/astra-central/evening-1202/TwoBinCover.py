"""Cover companion count pairs after fixing the two exact lower-bin counts."""

import argparse
import json
from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path

from CompanionCover import min_cut
from JointHighCompanions import UNITS, log_up, pack, split_count_table, unpack


@cache
def angular_cells(c,B,Y,r,step):
    j=r-1
    stop=((1-r*c)/step).__floor__()
    n=int((B-c)/step);m=int((Y-c)/step)
    assert c+n*step==B and c+m*step==Y and 0<n<m
    weights=[log_up(c+t*step,min(1,c+(t+1)*step)) for t in range(stop+1)]
    width=((sum(weights)**j).bit_length()+8)//8
    modulus=1 << (8*width*(stop+1))
    powers=[]
    for lo,hi in ((0,n),(n,m),(m,stop+1)):
        base=pack([0]*lo+weights[lo:hi],width)%modulus
        seq=[1]
        for _ in range(j):
            seq.append(seq[-1]*base%modulus)
        powers.append(seq)
    # Each intersected region gets whole-cell weight, including boundary cells.
    cuts=[]
    for lower,upper in ((c,B),(B,Y),(Y,1)):
        first=max(0,((1-upper-j*c)/step).__ceil__()-j)
        last=min(stop,((1-lower-j*c)/step).__floor__())
        cuts.append((first,last))
    result={(i,h):Q(0) for i in range(r+1) for h in range(r+1-i)}
    for i in range(j+1):
        for h in range(j-i+1):
            e=j-i-h
            packed=(powers[0][i]*powers[1][h]%modulus)*powers[2][e]%modulus
            row=unpack(packed,width,stop+1)
            den=UNITS**j*factorial(i)*factorial(h)*factorial(e)
            for (ix,iy),(lo,hi) in zip(((i+1,h),(i,h+1),(i,h)),cuts):
                if lo<=hi:
                    result[ix,iy]+=Q(sum(row[lo:hi+1]),den)
    return result


def two_bin_cover(a,c,B,Y,cap,target,mode,mesh=2000,certificate=None):
    step=Q(1,mesh)
    def bad(r,s):
        return r+s>target if mode=='sum' else min(r,s)>target
    orders=[r for r in range(1,cap+1) if any(bad(r,s) for s in range(1,cap+1))]
    mass={r:angular_cells(c,B,Y,r,step) for r in orders}
    by_high=split_count_table(a,c,B,Y,cap,step)
    total=Q(0)
    scale=10**14
    directions=[]
    for low_v in range(cap+1):
        for low_u in range(low_v,cap+1):
            # The analytic upper problem is symmetric after both physical
            # coordinate changes. The cover is still checked on actual counts.
            ids={}; edges=[]
            for side,lo,op in ((0,low_v,low_u),(1,low_u,low_v)):
                C=by_high[op]
                for r in orders:
                    for i in range(r-lo+1):
                        for j in range(cap-op+1):
                            v=ids[side,r,i,j]=2+len(ids)
                            fee=(scale*mass[r][lo,i]*(C[j]-C[j+1])).__ceil__()
                            edges.append((0,v,fee) if side==0 else (v,1,fee))
            large=sum(f for _,_,f in edges)+1
            for (side,r,i,j),v in ids.items():
                next_key=(side,r,i,j+1)
                if next_key in ids:
                    w=ids[next_key]
                    edges.append((w,v,large) if side==0 else (v,w,large))
            for r in orders:
                for s in orders:
                    if bad(r,s):
                        for i in range(r-low_v+1):
                            for j in range(s-low_u+1):
                                edges.append((ids[0,r,i,j],ids[1,s,j,i],large))
            reach=min_cut(2+len(ids),edges)
            fee=Q(0)
            threshold={}
            for side,lo,op in ((0,low_v,low_u),(1,low_u,low_v)):
                for r in orders:
                    for i in range(r-lo+1):
                        sel=[j for j in range(cap-op+1) if reach[ids[side,r,i,j]]==bool(side)]
                        h=sel[0] if sel else cap-op+1
                        assert sel==list(range(h,cap-op+1))
                        threshold[side,r,i]=h
                        fee+=mass[r][lo,i]*by_high[op][h]
            for r in orders:
                for s in orders:
                    if bad(r,s):
                        for i in range(r-low_v+1):
                            for j in range(s-low_u+1):
                                assert threshold[0,r,i]<=j or threshold[1,s,j]<=i
            total+=fee*(1 if low_v==low_u else 2)
            if certificate is not None:
                directions.append([low_v,low_u,[
                    [[threshold[side,r,i] for i in range(r-lo+1)] for r in orders]
                    for side,lo in enumerate((low_v,low_u))]])
    if certificate is not None:
        units=10**18
        payload={'a':str(a),'c':str(c),'B':str(B),'Y':str(Y),'cap':cap,'target':target,
                 'mode':mode,'mesh':mesh,'units':units,'orders':orders,
                 'mother_upper':[[[(mass[r][lo,i]*units).__ceil__() for i in range(r-lo+1)]
                                   for lo in range(r+1)] for r in orders],
                 'other_upper':[[(v*units).__ceil__() for v in row] for row in by_high],
                 'directions':directions}
        Path(certificate).write_text(json.dumps(payload,separators=(',',':'))+'\n',encoding='utf-8')
    return total


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for s in ('a','c','B','Y'):
        p.add_argument('--'+s,type=Q,required=True)
    p.add_argument('--cap',type=int,required=True)
    p.add_argument('--target',type=int,required=True)
    p.add_argument('--mode',choices=['sum','min'],required=True)
    p.add_argument('--mesh',type=int,default=2000)
    p.add_argument('--max-fee',type=Q)
    p.add_argument('--certificate',help='Write the outward cells and the incidence certificate')
    v=p.parse_args()
    val=two_bin_cover(v.a,v.c,v.B,v.Y,v.cap,v.target,v.mode,v.mesh,v.certificate)
    print('verified two-bin joint fee, integer upper over 10^12',(val*10**12).__ceil__(),float(val))
    if v.max_fee is not None:
        assert val<v.max_fee
