"""Combine interval-safe Buchstab bounds with the proven second-order switching row."""

import argparse
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys

import numpy as np
from MixedBuchstabCertificate import UNIT,INF,certify,up

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"weight-part"))
import Chen39BuchstabForwardCertificate as fw
from Chen39CompanionInverseCertificate import certify_row
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI,log_interval


@cache
def preparation(c,grid,companion_pair=None):
    fw.select_fine_mesh()
    D=Q(24999,50000)
    G,first,last=fw.GRID,fw.FIRST_CUT,fw.LAST_CUT
    ratio=grid//G
    first_c,second_c=companion_pair or (c,c)
    assert grid%G==0 and (first_c+second_c)/2==c
    keep={j*ratio:None for j in range(first,last+1)}
    certify(first_c,grid,D,Q(last,G),keep=keep,other_c=second_c)
    cuts=np.arange(first,last+1,dtype=np.int64)
    depth=int((D-fw.MIN_BUDGET)*G)
    budgets=int(D*grid)-np.arange(depth+1)*ratio
    # Store normalized mass divided by y in the convention of the older proof.
    # Very shallow upper cells can be omitted (infinity); the old proof only
    # uses these with positive signs. Pick a finite upper from the explicit
    # product models on the certified range before using the packed arrays.
    U,L=[],[]
    for cut in cuts.tolist():
        hi,lo=keep[cut*ratio]
        assert max(hi[budgets])<60*UNIT
        U.append(up(hi[budgets]*(fw.UNITS//UNIT)*G,cut))
        L.append(lo[budgets]*(fw.UNITS//UNIT)*G//cut)
    U,L=np.column_stack(U),np.column_stack(L)
    # Bounds in the reversed three-label integral are unchanged. Synchronous
    # updates give valid enclosures at each pass, without a convergence claim.
    fw.check_buchstab_cap()
    logs=[((lo*fw.LOG_UNITS).__floor__(),(hi*fw.LOG_UNITS).__ceil__())
          for j in range(first,last) for lo,hi in [log_interval(Q(j+1,j),terms=6)]]
    K=TIGHT_EULER_HI*Q(568,1000)/(D-4*c)
    n=len(cuts)
    rev=np.zeros((n,n),dtype=np.int64)
    for i in range(n):
        for j in range(i):
            b0,ar=Q(int(cuts[j])),Q(int(cuts[i]))
            shape=(1+b0/ar)*log_interval(ar/b0,terms=12)[1]-2+2*b0/ar
            rev[i,j]=(K*G*shape/b0*fw.UNITS).__ceil__()
    tight=up(rev*562,568)
    indices=np.arange(n)
    left=cuts[:,None]>=cuts[None,:]
    loglo=np.array([lo for lo,_ in logs],dtype=np.int64)
    loghi=np.array([hi for _,hi in logs],dtype=np.int64)
    # The scaled logarithm is ~10^10 and the scaled mass up to 5*10^12.
    # Split each multiplicand at LOG_UNITS before multiplication.
    smallbase=10**6
    def mul_log(value,lg,ceiling):
        vhi,vlo=value//smallbase,value%smallbase
        product=vhi*lg
        quotient,rest=product//smallbase,product%smallbase
        extra=rest*smallbase+vlo*lg
        return quotient+(up(extra,fw.LOG_UNITS) if ceiling else extra//fw.LOG_UNITS)
    for k in range(depth,-1,-1):
        child=k+cuts[:-1]+1
        ok=child<=depth
        child=np.minimum(child,depth)
        low=np.r_[0,np.cumsum(mul_log(L[child,indices[1:]],loglo,False)*ok)]
        high=np.r_[0,np.cumsum(mul_log(U[child,indices[:-1]],loghi,True)*ok)]
        con=np.column_stack((np.zeros(n,dtype=np.int64),np.cumsum(mul_log(L[child,:],
                            loglo[:,None],False).T*ok,axis=1)))
        diag=np.diag(con)
        neg=con.T-diag[None,:]+diag[:,None]-con
        missing=np.r_[0,np.cumsum(~ok)]
        known=missing[None,:]==missing[:,None]
        reverse=np.where(4*(G-k)>=25*cuts[:,None],tight,rev)
        eligible=left&((G-k)>5*cuts[:,None])
        for _ in range(4):
            uh,lh=U[k],L[k]
            u=np.where(left,uh[None,:]+low[None,:]-low[:,None],
                       np.where(known,uh[None,:]+high[None,:]-high[:,None],INF))
            l=np.where(left,np.where(known,lh[None,:]+high[None,:]-high[:,None],-INF),
                       lh[None,:]+low[None,:]-low[:,None])
            ur=np.where(eligible,uh[None,:]+reverse-neg//2,INF)
            U[k]=np.minimum(u.min(axis=1),ur.min(axis=1))
            L[k]=l.max(axis=1)
    assert U.min()>0 and L.min()>=0
    upper,lower=U.tolist(),L.tolist()
    revlist=[rev[i,:i].tolist() for i in range(n)]
    tightlist=[tight[i,:i].tolist() for i in range(n)]
    return keep,upper,lower,logs,revlist,tightlist


def hybrid(c,a,grid=10000,companion_pair=None):
    keep,original,lower,logs,revlist,tightlist=preparation(c,grid,companion_pair)
    upper=[row.copy() for row in original]
    G=fw.GRID
    D=Q(24999,50000)
    assert a*G==int(a*G)
    idx=int(a*G)-fw.FIRST_CUT
    fw.hybrid_mark(upper,lower,logs,revlist,tightlist,c,D,a,True)
    # At each outer prime, either the fine ordinary estimate or the new
    # two-level estimate provides an upper bound on the same marked sum.
    fineU,fineL=keep[int(a*grid)]
    def bound(residual):
        k=((D-residual)*G).__ceil__()
        fine=Q(int(fineU[(residual*grid).__floor__()]),UNIT)
        return min(fine,a*Q(upper[k][idx],fw.UNITS))
    base=max(a*Q(lower[0][idx],fw.UNITS),Q(int(fineL[int(D*grid)]),UNIT))
    return bound,base


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--a',type=Q,default=Q(105,1000))
    cli.add_argument('--c',type=Q,default=Q(33,10000))
    cli.add_argument('--L',type=Q,default=Q(29,100))
    cli.add_argument('--beta',type=Q,default=Q(491,1000))
    cli.add_argument('--cap',type=int,default=12)
    cli.add_argument('--grid',type=int,default=10000)
    args=cli.parse_args()
    mark,base=hybrid(args.c,args.a,args.grid)
    _,net=certify_row(args.cap,args.c,Q(31,5),args.beta,None,None,a=args.a,step=Q(1,4000),
                      dhr_depth=Q(19,2),mark_candidate=mark,base_candidate=base,
                      companion_pair=(args.c,args.c),mark_cut=args.L)
    print('new half-level remainder',float(net),flush=True)
