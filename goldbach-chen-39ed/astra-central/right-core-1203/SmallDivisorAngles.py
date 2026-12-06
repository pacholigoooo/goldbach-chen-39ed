"""Split one genuine product mother by two prime factors of bounded size."""

from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"evening-1202"))
from JointHighCompanions import UNITS,log_up,pack,unpack
from TwoBinCover import angular_cells


@cache
def two_small(rank,threshold,lower=Q(".0045"),only_bad=False):
    """Outward masses for fewer than two, or at least two, factors <= X^threshold."""
    b,y,step=map(Q,(".0245",".0815",".00025"))
    c=lower
    assert c<threshold<b and ((threshold-c)/step).denominator==1
    n=rank-1
    last=((1-rank*c)/step).__floor__()
    weights=[log_up(c+i*step,min(1,c+(i+1)*step)) for i in range(last+1)]
    width=((sum(weights)**n).bit_length()+8)//8
    modulus=1<<(8*width*(last+1))
    ends=[0,int((threshold-c)/step),int((b-c)/step),int((y-c)/step),last+1]
    powers=[]
    for lo,hi in zip(ends,ends[1:]):
        base=pack([0]*lo+weights[lo:hi],width)%modulus
        row=[1]
        for _ in range(n):
            row.append(row[-1]*base%modulus)
        powers.append(row)
    cuts=[]
    for lo,hi in zip((c,threshold,b,y),(threshold,b,y,1)):
        cuts.append((max(0,((1-hi-n*c)/step).__ceil__()-n),
                     min(last,((1-lo-n*c)/step).__floor__())))
    result=[[[Q(0) for _ in range(rank-l+1)] for l in range(rank+1)] for _ in range(2)]
    for a in range(2 if only_bad else n+1):
        for v in range(n-a+1):
            for h in range(n-a-v+1):
                rem=n-a-v-h
                polynomial=1
                for row,degree in zip(powers,(a,v,h,rem)):
                    polynomial=polynomial*row[degree]%modulus
                coeff=unpack(polynomial,width,last+1)
                den=UNITS**n*factorial(a)*factorial(v)*factorial(h)*factorial(rem)
                for idx,(lo,hi) in enumerate(cuts):
                    if lo<=hi:
                        many=int(a+(idx==0)>=2)
                        if many and only_bad:
                            continue
                        low=a+v+(idx<=1)
                        mid=h+(idx==2)
                        result[many][low][mid]+=Q(sum(coeff[lo:hi+1]),den)
    return [[[ (mass*10**18).__ceil__() for mass in row] for row in part] for part in result]


@cache
def joint_short_product(rank,sigma,band_step):
    """Upper angular mass where the two least exponents have sum > sigma."""
    c,b,y,step=map(Q,(".0045",".0245",".0815",".00025"))
    z=sigma/2
    assert c<z<b and ((z-c)/step).denominator==1 and (band_step/step).denominator==1
    result=angular_cells(z,b,y,rank,step).copy()
    n=rank-2
    left=c
    while left<z:
        right=min(z,left+band_step)
        v=sigma-right
        # With a unique prime in (left,right], the other primes exceed v.
        last=((1-left-(n+1)*v)/step).__floor__()
        if last<0:
            left=right
            continue
        marks=[log_up(v+i*step,min(1,v+(i+1)*step)) for i in range(last+1)]
        width=((sum(marks)**n).bit_length()+8)//8
        modulus=1<<(8*width*(last+1))
        ends=[0,max(0,int((b-v)/step)),int((y-v)/step),last+1]
        assert ends==sorted(ends)
        polys=[]
        for lo,hi in zip(ends,ends[1:]):
            base=pack([0]*lo+marks[lo:hi],width)%modulus
            powers=[1]
            for _ in range(n):
                powers.append(powers[-1]*base%modulus)
            polys.append(powers)
        ranges=((v,b),(max(v,b),y),(y,1))
        cuts=[(max(0,((1-right-hi-n*v)/step).__ceil__()-n),
               min(last,((1-left-lo-n*v)/step).__floor__())) if lo<hi else (1,0)
              for lo,hi in ranges]
        x_weight=Q(log_up(left,right),UNITS)/(1-right)
        for lo in range(n+1):
            if v>=b and lo:
                continue
            for mid in range(n-lo+1):
                rem=n-lo-mid
                poly=polys[0][lo]*polys[1][mid]%modulus*polys[2][rem]%modulus
                coeff=unpack(poly,width,last+1)
                den=UNITS**n*factorial(lo)*factorial(mid)*factorial(rem)
                for idx,(first,stop) in enumerate(cuts):
                    if first<=stop:
                        result[lo+1+(idx==0),mid+(idx==1)]+=x_weight*Q(sum(coeff[first:stop+1]),den)
        left=right
    return [[(result[l,i]*10**18).__ceil__() for i in range(rank-l+1)] for l in range(rank+1)]
