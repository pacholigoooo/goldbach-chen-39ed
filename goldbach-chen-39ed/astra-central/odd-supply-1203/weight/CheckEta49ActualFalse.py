"""Outward nonoverlapping price of the .49 clipped two-centre character defect."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1]/"weight-part"),
               str(HERE.parents[2].parent/"tools")]
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI as E, log_interval
from Chen39DHRLayeredCertificate import dickman_lower, RHO_MESH as M, OUTPUT_SCALE

S = 10**15
A, C, CP, D, ETA = map(Q, (".092", ".0033", ".0035", ".49998", ".49"))


def logup(y):
    upper=Q(0)
    while y>2:
        upper += log_interval(Q(2))[1]
        y /= 2
    return upper+log_interval(y)[1]


def sqrtlo(q):
    n=10**12
    return Q(isqrt((q*n*n).__floor__()),n)


@cache
def prefixes():
    rho, _ = dickman_lower()
    out=[[0,0,0]]
    for k,w in enumerate(rho[1:]):
        a,b,c=out[-1]
        out.append([a+int(w),b+(2*k+1)*int(w),c+(3*k*k+3*k+1)*int(w)])
    return out


def integral(limit, p):
    n=(M*limit/A).__floor__()
    assert n>=0
    u,v,w=prefixes()[n]
    value=limit*u-A*Q(v,2*M)
    if p==2:
        value=limit**2*u-limit*A*Q(v,M)+A**2*Q(w,3*M*M)
    return value/(M*OUTPUT_SCALE)


def two_prime(level):
    return 2*E**3*C*CP/integral(level/2,2)


def one_prime(level, inert, split):
    mean=(inert+split)/2
    return E**2*C*CP/(sqrtlo(inert*split)*integral(level/2-mean,1))



@cache
def symmetric_exact(rough):
    # Integrate the second Dickman variable by right endpoints in blocks.
    # Its step-table mass, and the first truncated integral, are both lower.
    if rough>=D/2:
        return two_prime(D)
    zero=prefixes()
    stride=16
    cutoff=min(len(zero)-1,(M*D/(2*rough)).__floor__())
    accum=0
    for low in range(0,cutoff,stride):
        high=min(cutoff,low+stride)
        mass=Q(zero[high][0]-zero[low][0],M*OUTPUT_SCALE)
        remaining=D/2-rough*Q(high,M)
        term=mass*integral(remaining,1)
        accum += (term*S).__floor__()
    return E**3*C*CP/(rough*Q(accum,S))


def long_mark_free(g, split, mesh=200):
    baseline=min(one_prime(D,g,split),symmetric_exact(g))
    price=0
    first=2*g if g>=1-2*ETA else 4*(1-2*ETA)
    for j in range((first*mesh).__floor__(),mesh):
        low=max(first,Q(j,mesh))
        high=Q(j+1,mesh)
        clean=symmetric_exact(low/2)
        price += (S*(high-low)*min(baseline,clean)).__ceil__()
    return first*baseline+Q(price,S)

def exact_angle():
    # One split: the clipping threshold is the inert exponent 1/2.
    one=logup(2*(1-C))+logup((1-ETA)/ETA)/2
    # Two split: clipped weight is always 4x and cancels the inert density.
    length=1-2*ETA-C
    two=length*logup((1-C-ETA)/ETA)/(2*ETA)
    return (S*one).__ceil__(),(S*two).__ceil__()


@cache
def short_mark(g, mesh=1000):
    result=0
    ranges=((C,min(g,1-2*ETA),2),(max(C,1-2*ETA),g,1))
    for first,last,kappa in ranges:
        if first>=last:
            continue
        for j in range((first*mesh).__floor__(),(last*mesh).__ceil__()):
            lo=max(first,Q(j,mesh))
            hi=min(last,Q(j+1,mesh))
            result += (S*kappa*(hi-lo)*two_prime(D-hi)).__ceil__()
    return Q(result,S)



def angle_count():
    # Unclipped indicator of a composite false mother.
    h1=logup((1-ETA)*(1-C)/(ETA*C))/2
    h2=logup((1-2*ETA)/C)*logup((1-C-ETA)/ETA)/(8*ETA)
    return (S*h1).__ceil__(),(S*h2).__ceil__()


@cache
def short_mark_count(g, mesh=2000):
    result=0
    for j in range((C*mesh).__floor__(),(g*mesh).__ceil__()):
        lo=max(C,Q(j,mesh))
        hi=min(g,Q(j+1,mesh))
        result += (S*logup(hi/lo)*two_prime(D-hi)/2).__ceil__()
    return Q(result,S)

def main():
    angle=sum(exact_angle())
    print("clipped angles",*exact_angle(),"scale",S)
    print("second true-prime-side upper",(S*two_prime(D)).__ceil__())
    best=None
    for g in map(Q, (".045",".05",".06",".07",".08",".09",".10",".11",".12",".13",".14",".15")):
        for b in map(Q, (".045",".05",".06",".07",".08",".09",".10",".11",".12",".13",".14",".15")):
            rate1=one_prime(D,g,b)
            rate2=short_mark(g)
            rate3=two_prime(D)
            fee=(angle*(rate1+rate2+rate3)).__ceil__()
            tup=(fee,g,b,rate1,rate2,rate3)
            best=min(tup,best) if best else tup
    fee,g,b,*rates=best
    print("best tight debit",fee,"inert and split",g,b,
          "rates up", *((x*S).__ceil__() for x in rates))
    layered=[]
    for g in map(Q, (".02",".025",".03",".035",".04",".045",".05",".055",".06",".07",".08",".09",".10",".11",".12")):
        b=min((Q(i,100) for i in range(5,13)), key=lambda b: one_prime(D,g,b))
        rates=long_mark_free(g,b),short_mark(g),two_prime(D)
        layered.append(((angle*sum(rates)).__ceil__(),g,b,rates))
    fee,g,b,rates=min(layered)
    print("layer cake",fee,"inert and split",g,b,
          "rates up", *((x*S).__ceil__() for x in rates))
    raw_angles=angle_count()
    exact_delete=[]
    for g in map(Q, (".02",".025",".03",".035",".04",".045",".05",".055",".06",".07",".08")):
        b=min((Q(i,100) for i in range(5,14)), key=lambda b: one_prime(D,g,b))
        rates=min(symmetric_exact(g),one_prime(D,g,b)),short_mark_count(g),two_prime(D)
        exact_delete.append(((sum(raw_angles)*sum(rates)).__ceil__(),g,b,rates))
    fee,g,b,rates=min(exact_delete)
    print("raw angles",*raw_angles)
    print("raw excision",fee,"inert and split",g,b,
          "rates up", *((x*S).__ceil__() for x in rates))


if __name__=="__main__":
    main()






