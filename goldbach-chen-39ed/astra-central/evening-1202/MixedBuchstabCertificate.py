"""Outward integer bounds for high-primary, two-short-color Buchstab rows.

All divisions used in a certificate are integer floors or ceilings. Numpy is
used for batches of bounded int64 operations, never for floating-point bounds.
"""

import argparse
from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"weight-part"))
from Chen39InteriorExcisionCertificate import (
    TIGHT_EULER_HI, TIGHT_EULER_LO, check_tight_euler, log_interval,
)
from Chen39TightDHR import dhr_envelopes
from Chen39DHRLayeredCertificate import OUTPUT_SCALE, RHO_MESH, dickman_lower

INIT=10**7
UNIT=10**9
INF=10**14
MESH=10000
E2_HI=(2*TIGHT_EULER_HI*INIT).__ceil__()


def up(n,d):
    return -((-n)//d)


@cache
def linear_table():
    # Enclosures for s F(s), s f(s), initially divided by 2 exp(gamma).
    precision=10**13
    size=16*MESH
    flo,fhi,Flo,Fhi=[[0]*(size+1) for _ in range(4)]
    alo=ahi=precision
    blo=bhi=0
    for i in range(1,size+1):
        if i>3*MESH:
            alo+=flo[i-MESH-1]//MESH
            ahi+=up(fhi[i-MESH],MESH)
        if i>2*MESH:
            blo+=Flo[i-MESH]//MESH
            bhi+=up(Fhi[i-MESH-1],MESH)
        flo[i]=blo*MESH//i
        fhi[i]=up(bhi*MESH,i)
        Flo[i]=alo*MESH//i
        Fhi[i]=up(ahi*MESH,i)
    ehi,elo=2*TIGHT_EULER_HI,2*TIGHT_EULER_LO
    Fu=np.array([up(hi*ehi.numerator*INIT,precision*ehi.denominator) for hi in Fhi],dtype=np.int64)
    fl=np.array([lo*elo.numerator*INIT//(precision*elo.denominator) for lo in flo],dtype=np.int64)
    # s(F_1-f_1)=2 exp(gamma) rho(s-1) and rho(m)<=1/m! for integer m>=1.
    for m in range(4,17):
        gap=up(E2_HI,m*factorial(m-1))
        sl=slice(m*MESH,min(size+1,(m+1)*MESH))
        Fu[sl]=np.minimum(Fu[sl],INIT+gap)
        fl[sl]=np.maximum(fl[sl],INIT-gap)
    return fl,Fu


@cache
def companion_models():
    mesh,units=32000,10**14
    _,Fu,fl,_=dhr_envelopes(mesh=mesh,scale=units,end=14)
    answer=[]
    for i in range(16,57):
        upper=8*TIGHT_EULER_HI**2*Q(Fu[i*mesh//4],units)
        lower=8*TIGHT_EULER_LO**2*Q(fl[i*mesh//4],units)
        answer.append((i,(upper*INIT).__ceil__(),max(0,(lower*INIT).__floor__())))
    return answer


def linear_bounds(num,den):
    fl,Fu=linear_table()
    good=num>0
    nn=np.maximum(num,1)
    idx=np.minimum(16*MESH,(nn*MESH)//den)
    upper=np.where(nn<=3*den,up(E2_HI*den,nn),Fu[idx])
    lower=np.where(nn<=2*den,0,fl[idx])
    # Values above 20 only occur in very shallow upper rows. Omit that
    # candidate, so every multiplication below is bounded in signed int64.
    valid=good&(upper<=20*INIT)
    return lower,np.minimum(upper,20*INIT),valid


@cache
def side_options(ic,other):
    if other==ic:
        return [(up(ic*s,4),F,f) for s,F,f in companion_models()]
    flo,Fhi=linear_table()
    big,small=max(ic,other),min(ic,other)
    by_cost={}
    for ib in range(8,19):
        Fb,fb=int(Fhi[ib*MESH//2]),int(flo[ib*MESH//2])
        for js in range(9,21):
            Fs,fs=int(Fhi[js*MESH//2]),int(flo[js*MESH//2])
            cost=up(ib*big+js*small,2)
            U=up(Fb*Fs,INIT)
            L=max(0,(fb*Fs+Fb*(fs-Fs))//INIT)
            lastU,lastL=by_cost.get(cost,(INF,0))
            by_cost[cost]=(min(lastU,U),max(lastL,L))
    return [(cost,U,L) for cost,(U,L) in sorted(by_cost.items())]


def initial(k,j,ic,factorable,other=None):
    other=ic if other is None else other
    largest=max(ic,other)
    U=np.full_like(k,INF); L=np.zeros_like(k)
    for cost,F2,f2 in side_options(ic,other):
        # Reserve the complete short-color modulus in the longer bin of the
        # residual split. For the remaining small levels reserve one short
        # exponent to guarantee greedy two-bin support prime by prime.
        reserve=np.where(k>=2*cost,0,largest) if factorable else 0
        f,F,valid=linear_bounds(k-cost-reserve,j)
        hi=up(F*F2,INIT)*(UNIT//INIT)
        lo=((f-F)*F2+F*f2)//INIT*(UNIT//INIT)
        U=np.minimum(U,np.where(valid,hi,INF))
        L=np.maximum(L,np.where(valid,lo,0))
    # At great depths use the exact gap identity separately in three linear
    # colors. Reserving ic gives clear two-bin support when that is required.
    common=(k-(largest if factorable else 0))//(j+ic+other)
    table=np.array([INIT if s<4 else up(E2_HI,s*factorial(s-1)) for s in range(51)],dtype=np.int64)
    gap=table[np.clip(common,0,50)]
    single=INIT+gap
    Fsq=up(single*single,INIT)
    hi=up(single*Fsq,INIT)*(UNIT//INIT)
    lo=(INIT-up(3*gap*Fsq,INIT))*(UNIT//INIT)
    U=np.minimum(U,np.where(common>=4,hi,INF))
    L=np.maximum(L,np.where(common>=4,lo,0))
    return U,L


@cache
def selberg_tables():
    lower,prefix=dickman_lower()
    lim=min(6*RHO_MESH,len(lower)-2)
    area_table=np.array([int(x)*INIT//(RHO_MESH*OUTPUT_SCALE) for x in prefix],dtype=np.int64)
    rho_hi=np.full(lim+1,OUTPUT_SCALE,dtype=np.int64)
    for i in range(RHO_MESH+1,lim+1):
        rho_hi[i]=rho_hi[i-1]-lower[i-RHO_MESH]//i
    rho_table=np.array([up(int(r)*INIT,OUTPUT_SCALE) for r in rho_hi],dtype=np.int64)
    return lim,area_table,rho_table


def selberg(k,jlo,jhi,ic,other=None):
    # Uniform in y in [jlo,jhi]/grid. E(C)=2c, E(C^2)=5c^2,
    # E(C^3)=44c^3/3. This option is only used at ordinary level.
    lim,area_table,rho_table=selberg_tables()
    idx=np.minimum(lim,(k*RHO_MESH)//(2*jhi))
    area=area_table[idx]
    other=ic if other is None else other
    mean=ic+other
    squares=ic**2+other**2
    simple=area-up(mean*INIT,jlo)
    density_loss=up(mean*rho_table[idx],jlo)
    mom2=up((2*mean**2+squares)*INIT,4*jlo**2)
    mom3=up((6*mean**3+9*mean*squares+2*(ic**3+other**3))*INIT,36*jlo**3)
    denom=np.maximum(simple,np.where(idx>RHO_MESH,area-density_loss-up((mom2+mom3)*RHO_MESH,np.maximum(1,idx)),0))
    ehi=(TIGHT_EULER_HI*INIT).__ceil__()
    return np.where(denom>0,up(ehi*UNIT,np.maximum(1,denom)),INF)


def certify(c,grid,level_top,y_top,factorable=False,keep=None,other_c=None):
    ic=int(c*grid)
    other_c=c if other_c is None else other_c
    other=int(other_c*grid)
    start_cut=min(ic,other)
    assert Q(ic,grid)==c and Q(other,grid)==other_c
    k=np.arange(int(level_top*grid)+1,dtype=np.int64)
    assert len(k)<100000 and UNIT//INIT==100
    U,L=initial(k,start_cut,ic,factorable,other)
    if not factorable:
        U=np.minimum(U,selberg(k,start_cut,start_cut,ic,other))
    for j in range(start_cut,int(y_top*grid)):
        hi=j+1
        Ucell,Lcell=initial(k,hi,ic,factorable,other)
        if not factorable:
            Ucell=np.minimum(Ucell,selberg(k,j,hi,ic,other))
        Uend,Lend=Ucell.copy(),Lcell.copy()
        start=(2 if factorable else 1)*hi
        for first in range(start,len(k),hi):
            end=min(first+hi,len(k))
            r=slice(first,end); child=slice(first-hi,end-hi)
            # x integrates exactly against dx/x^2. A child's lower level
            # works on the entire exponent cell and is already evaluated.
            upper=np.where(U[r] < INF, np.minimum(INF, U[r]+up(U[r]-Lcell[child],j)), INF)
            lower=np.where(Ucell[child] < INF, np.maximum(0, L[r]+(L[r]-Ucell[child])//j), 0)
            Ucell[r]=np.minimum(Ucell[r],np.maximum(U[r],upper))
            Lcell[r]=np.maximum(Lcell[r],np.minimum(L[r],lower))
            Uend[r]=np.minimum(Uend[r],upper)
            Lend[r]=np.maximum(Lend[r],lower)
        U=np.minimum.accumulate(Uend)
        L=np.maximum.accumulate(Lend)
        if keep is not None and hi in keep:
            keep[hi]=(U.copy(),L.copy())
    assert U.min()>=UNIT and L.max()<=UNIT
    return U,L


def run(args):
    check_tight_euler()
    c,a,Lcut=args.c,args.a,args.L
    D=Q(24999,50000)
    grid=args.grid
    assert (a*grid).denominator==(Lcut*grid).denominator==1
    U,L=certify(c,grid,D,a)
    base=Q(int(L[int(D*grid)]),UNIT)
    mark=Q(0)
    for j in range(int(a*grid),int(Lcut*grid)):
        k=((D-Q(j+1,grid))*grid).__floor__()
        mark+=Q(int(U[k]),2*UNIT)*log_interval(Q(j+1,j),terms=4)[1]
    print("Buchstab baseline lower, half-mark upper",float(base),float(mark),flush=True)
    if args.rows:
        for r in (Q(205,1000),Q(235,1000),Q(26,100),Q(29,100),Q(32,100),Q(35,100),Q(395,1000)):
            print(r,Q(int(U[int(r*grid)]),UNIT),Q(int(L[int(r*grid)]),UNIT))
    return base,mark


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--a',type=Q,default=Q(105,1000))
    cli.add_argument('--c',type=Q,default=Q(33,10000))
    cli.add_argument('--L',type=Q,default=Q(29,100))
    cli.add_argument('--grid',type=int,default=10000)
    cli.add_argument('--rows',action='store_true')
    run(cli.parse_args())
