"""Floating search for an exceptional large-factor tail in both companions."""

from math import comb,factorial,log
from functools import cache
import argparse
import numpy as np

from ExploreLowerCap import D,E,inverse_coeff,tail,dickman_lower,RHO_MESH,OUTPUT_SCALE


@cache
def small_count_tail(c,Y,cap,hmax,step=.0005):
    starts=np.arange(c,1,step)
    masses=np.log(np.minimum(1,starts+step)/starts)
    low=np.where(starts+step<=Y+1e-12,masses,0)
    high=masses-low
    size=1<<(2*len(starts)).bit_length()
    low_fft=np.fft.rfft(low,n=size); high_fft=np.fft.rfft(high,n=size)
    row=np.zeros((hmax,len(starts)));row[0,0]=1.
    answer=np.zeros(hmax)
    for j in range(1,34):
        trans=np.fft.rfft(row,n=size,axis=1)
        freq=trans*high_fft
        freq[1:]+=trans[:-1]*low_fft
        row=np.maximum(0,np.fft.irfft(freq,n=size,axis=1)[:,:len(starts)]/j)
        if j>=cap:
            # The determinant cofactor is small only if S >= 1-Y.
            end=int((1-(j+1)*c)/step)+1
            last_large=int((1-Y-j*c)/step)+1
            end=max(0,end); last_large=min(end,max(0,last_large))
            for h in range(1,hmax+1):
                answer[h-1]+=row[:h-1,:end].sum()+row[h-1,:last_large].sum()
    return answer


def search(a,c,L,cap,thresholds):
    K=inverse_coeff(a,c)
    for target in thresholds:
        best=[]
        for iy in range(10,102):
            Y=round(c+iy*.0005,6)
            s=small_count_tail(c,Y,target,11)
            for h in range(3,12):
                for k in range(2,h+1):
                    R=D-2*k*Y
                    if R<=4*c:
                        continue
                    # Simple high-first Selberg using the mean of two short colors.
                    W=2*E*a/(R-4*c)
                    # For R/2<=a both t branches have constant density all the way.
                    # Otherwise W is an optimistic proxy used just for parameter search.
                    common=W*log(Y/c)**(2*k)/(factorial(k)*comb(h,k))**2
                    total=K*s[h-1]+common
                    best.append((total,Y,h,k,K*s[h-1],common))
        print('a,c,threshold, best joint-bad candidates',a,c,target,sorted(best)[:4],flush=True)


@cache
def conditional_cost(a,c,Y,hmax):
    step=.00025
    starts=np.arange(c,Y-1.e-10,step)
    weights=np.log(np.minimum(Y,starts+step)/starts)
    size=1<<(int(D/step)+len(starts)).bit_length()
    transform=np.fft.rfft(weights,n=size)
    rho=np.array(dickman_lower()[0])/OUTPUT_SCALE
    xx=np.arange(len(rho))/RHO_MESH
    F=np.r_[0,np.cumsum(rho[1:])/RHO_MESH]
    M=np.r_[0,np.cumsum(rho[1:]*xx[1:])/RHO_MESH]
    inv0=inverse_coeff(a,c)/2
    moments=[inv0]
    for k in range(1,hmax+1):
        if k*Y>=.49:
            break
        coeff=np.maximum(0,np.fft.irfft(transform**k,n=size)[:k*(len(starts)-1)+1])
        Sh=k*(c+step)+np.arange(len(coeff))*step
        h=(D-Sh)/2-c
        v=np.maximum(h/a,1.e-8)
        I=v*np.interp(v,xx,F)-np.interp(v,xx,M)
        weak=E**2*c/(a*np.maximum(I,1.e-12))
        strong=2*E**2*a*c/np.maximum(h,1.e-8)**2
        moments.append(float(np.sum(coeff*(weak+strong)/(2*factorial(k)))))
    return tuple(min(cost/comb(i,k) for k,cost in enumerate(moments) if k<=i)
                 for i in range(hmax+2))


def conditional(a,c,thresholds):
    for target in thresholds:
        best=[]
        for iy in range(16,165,2):
            Y=round(c+iy*.0005,6)
            hmax=15
            cum=small_count_tail(c,Y,target,hmax)
            angular=np.r_[np.diff(np.r_[0,cum]),max(0,tail(c,target)-cum[-1])]
            costs=conditional_cost(a,c,Y,hmax)
            total=sum(v*(costs[i]+costs[i+1]) for i,v in enumerate(angular))
            best.append((total,Y))
        print('a,c,min cap,ordered-by-small-count reverse estimates',a,c,target,sorted(best)[:6],flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('a','c','L'):
        p.add_argument('--'+name,type=float,required=True)
    p.add_argument('--threshold',type=int,nargs='+',default=[8,9,10])
    p.add_argument('--conditional',action='store_true')
    v=p.parse_args()
    if v.conditional:
        conditional(v.a,v.c,tuple(v.threshold))
    else:
        search(v.a,v.c,v.L,12,tuple(v.threshold))
