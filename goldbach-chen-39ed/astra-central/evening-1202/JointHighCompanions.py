"""Upper bound when both actual companions exceed J while already within cap K."""

import argparse
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, lcm
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'weight-part'))
from Chen39CompanionInverseCertificate import tail_multiplier
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI,log_interval
from Chen39DHRLayeredCertificate import OUTPUT_SCALE,RHO_MESH,dickman_lower

D=Q(24999,50000)
UNITS=10**9


def pack(coeffs,width):
    return int.from_bytes(b''.join(x.to_bytes(width,'little') for x in coeffs),'little')


def unpack(value,width,count):
    data=value.to_bytes(width*count,'little')
    return [int.from_bytes(data[j:j+width],'little') for j in range(0,len(data),width)]


@cache
def log_up(left,right):
    return (log_interval(right/left,terms=7)[1]*UNITS).__ceil__()


@cache
def angular(c,Y,first_order,last_order,step):
    """All true factor orders are finite. Last exponent is exactly 1-sum."""
    low_cells=int((Y-c)/step)
    assert Y==c+low_cells*step
    size=((1-c)/step).__ceil__()
    marks=[log_up(c+j*step,min(1,c+(j+1)*step)) for j in range(size)]
    total=sum(marks)
    result=[Q(0)]*(last_order+1)
    for order in range(first_order,last_order+1):
        j=order-1
        lastdeg=((1-c-j*c)/step).__floor__()
        if lastdeg<0:
            continue
        width=((total**j).bit_length()+8)//8
        modulus=1 << (8*width*(lastdeg+1))
        low=pack(marks[:low_cells],width)%modulus
        high=pack([0]*low_cells+marks[low_cells:lastdeg+1],width)%modulus
        lows,highs=[1],[1]
        for _ in range(j):
            lows.append(lows[-1]*low%modulus)
            highs.append(highs[-1]*high%modulus)
        # A box may meet the face last=Y; charging it on each side is outward.
        last_large=min(lastdeg,((1-Y-j*c)/step).__floor__())
        first_small=max(0,((1-Y-j*c)/step).__ceil__()-j)
        for h in range(j+1):
            row=unpack(lows[h]*highs[j-h]%modulus,width,lastdeg+1)
            denominator=UNITS**j*factorial(h)*factorial(j-h)
            if last_large>=0:
                result[h]+=Q(sum(row[:last_large+1]),denominator)
            result[h+1]+=Q(sum(row[first_small:]),denominator)
    return result


@cache
def dickman_prefix():
    rho,_=dickman_lower()
    mass=[0];moment=[0]
    for j,v in enumerate(rho[1:]):
        mass.append(mass[-1]+int(v))
        moment.append(moment[-1]+(2*j+1)*int(v))
    return mass,moment


@cache
def inverse_upper(a,c,R,other):
    radius=R/2
    assert radius>0 and other>=c
    e=TIGHT_EULER_HI
    def positive(x):
        return max(0,x)
    # Restrict Dickman variables to [0,1], where their density is constant.
    cube=(radius**3-positive(radius-a)**3-positive(radius-other)**3
          +positive(radius-a-other)**3)/(6*a*other)
    square=(radius**3-positive(radius-other)**3)/(3*other)
    weak=e**3*c/cube
    strong=2*e**3*a*c/square
    if radius>other:
        d=(radius-other)/a
        index=(d*RHO_MESH).__floor__()
        masses,moments=dickman_prefix()
        numerator=2*index*masses[index]-moments[index]
        if numerator>0:
            integral=Q(numerator,2*RHO_MESH**2*OUTPUT_SCALE)
            weak=min(weak,e**2*c/(a*integral))
        strong=min(strong,2*e**2*a*c/(radius-other)**2)
    if radius>a+other:
        weak=min(weak,e*c/(radius-a-other))
    return c/other*(weak+strong)/2


@cache
def factor_moments(a,c,Y,cap,step,exact_counts):
    m=int((Y-c)/step)
    assert c+m*step==Y
    labels=[log_up(c+j*step,c+(j+1)*step) for j in range(m)]
    sums=[tail_multiplier(a,c,c,D)/2]
    exact=[inverse_upper(a,c,D,Y)] if exact_counts else []
    for k in range(1,cap+2):
        if k*Y+Q(1,10000)>=D:
            break
        width=((sum(labels)**k).bit_length()+8)//8
        row=unpack(pack(labels,width)**k,width,k*(m-1)+1)
        numerator=exact_numerator=0
        for d,value in enumerate(row):
            if value:
                residual=D-(k*c+(d+k)*step)
                cost=(inverse_upper(a,c,residual,c)*UNITS).__ceil__()
                numerator+=value*cost
                if exact_counts:
                    exact_cost=(inverse_upper(a,c,residual,Y)*UNITS).__ceil__()
                    exact_numerator+=value*exact_cost
        sums.append(Q(numerator,UNITS**(k+1)*factorial(k)))
        if exact_counts:
            exact.append(Q(exact_numerator,UNITS**(k+1)*factorial(k)))
    upper=[min(v/comb(i,k) for k,v in enumerate(sums) if k<=i)
           for i in range(cap+2)]
    upper[cap+1]=Q(0)
    for i in reversed(range(min(len(exact),cap+1))):
        upper[i]=min(upper[i],exact[i]+upper[i+1])
    return upper


@cache
def split_count_table(a,c,B,Y,cap,step):
    """Condition on the exact low-bin count j, then bound the high-bin count."""
    n=int((B-c)/step)
    m=int((Y-B)/step)
    assert n>0 and m>0 and c+n*step==B and B+m*step==Y
    assert cap*B+Q(1,10000)<D
    low=[log_up(c+i*step,c+(i+1)*step) for i in range(n)]
    high=[log_up(B+i*step,B+(i+1)*step) for i in range(m)]
    width=((sum(low+high)**cap).bit_length()+8)//8
    low_base,high_base=pack(low,width),pack(high,width)
    low_powers,high_powers=[1],[1]
    for _ in range(cap):
        low_powers.append(low_powers[-1]*low_base)
        high_powers.append(high_powers[-1]*high_base)
    result=[]
    for j in range(cap+1):
        factorials=[]
        exact=[]
        for k in range(cap-j+1):
            if j*B+k*Y+Q(1,10000)>=D:
                break
            coeff=unpack(low_powers[j]*high_powers[k],width,j*(n-1)+k*(m-1)+1)
            lower_start=j*c+k*B
            sums=[0,0]
            for d,v in enumerate(coeff):
                if v:
                    R=D-lower_start-(d+j+k)*step
                    for h,b in enumerate((B,Y)):
                        sums[h]+=v*(inverse_upper(a,c,R,b)*UNITS).__ceil__()
            den=UNITS**(j+k+1)*factorial(j)*factorial(k)
            factorials.append(Q(sums[0],den))
            exact.append(Q(sums[1],den))
        by_high=[min(v/comb(h,k) for k,v in enumerate(factorials) if k<=h)
                 for h in range(cap-j+1)]+[Q(0)]
        for h in reversed(range(len(exact))):
            by_high[h]=min(by_high[h],exact[h]+by_high[h+1])
        result.append([min(by_high[:i+1]) for i in range(len(by_high))])
    return result


@cache
def split_moments(a,c,B,Y,cap,step):
    rows=split_count_table(a,c,B,Y,cap,step)
    return [sum(row[max(0,i-j)] for j,row in enumerate(rows)) for i in range(cap+2)]


@cache
def truncated_moments(a,c,Y,cap,step):
    """Pay the far end of each exact-count sum by convex subset moments."""
    grid=lcm(c.denominator,Y.denominator,step.denominator,1000)
    A=int(c*grid); Z=int(Y*grid); u=int(step*grid)
    m=(Z-A)//u
    assert A+m*u==Z
    marks=[log_up(c+j*step,c+(j+1)*step) for j in range(m)]
    width=((sum(marks)**cap).bit_length()+8)//8
    base=pack(marks,width)
    polys=[1]
    for _ in range(cap):
        polys.append(polys[-1]*base)
    exact_prefix={}
    subset={}
    threshold_step=max(1,grid//200)
    # Every admitted exact-count cell must leave positive distribution level.
    truncations=[int(Q(i,100)*grid) for i in range(20,46,1)
                 if Q(i,100)+cap*step+Q(1,10000)<D]
    for k in range(cap+1):
        row=unpack(polys[k],width,k*(m-1)+1)
        den=UNITS**(k+1)*factorial(k)
        prefix=[0]
        for d,v in enumerate(row):
            lo=k*A+d*u
            if lo>truncations[-1]:
                break
            R=D-Q(lo+k*u,grid)
            weight=(inverse_upper(a,c,R,Y)*UNITS).__ceil__()
            prefix.append(prefix[-1]+weight*v)
        exact_prefix[k]=[(H,Q(prefix[max(0,min(len(prefix)-1,(H-k*A)//u+1))],den))
                         for H in truncations]
        if k==0 or k*Y+Q(1,10000)>=D:
            continue
        upper_x=[k*(A+u)+j*u for j in range(len(row))]
        weighted=[v*(inverse_upper(a,c,D-Q(x,grid),c)*UNITS).__ceil__()
                  for v,x in zip(row,upper_x)]
        subsets=[]
        for h in range(0,upper_x[-1],threshold_step):
            entries=[(x-h,w) for x,w in zip(upper_x,weighted) if x>h]
            wx=[sum(w*d**power for d,w in entries) for power in (1,2,3)]
            subsets.append((h,[Q(val,den) for val in wx]))
        subset[k]=subsets
    threshold_fees=[Q(0)]*(cap+2)
    old=factor_moments(a,c,Y,cap,step,True)
    for i in reversed(range(cap+1)):
        cost=old[i]
        for H,short in exact_prefix[i]:
            if short+threshold_fees[i+1]>=cost:
                continue
            if i*Z<=H:
                cost=short+threshold_fees[i+1]
                continue
            high=old[i]
            for k,parts in subset.items():
                if k>i:
                    continue
                for h,vals in parts:
                    center=Q(k*H,i)-h
                    if center<=0:
                        break
                    normal=comb(i,k)
                    for power,val in enumerate(vals,1):
                        high=min(high,val/(normal*center**power))
            cost=min(cost,short+high+threshold_fees[i+1])
        threshold_fees[i]=cost
    return threshold_fees


def companion_bounds(a,c,Y,cap,step,exact_counts,split,truncated):
    bounds=factor_moments(a,c,Y,cap,step,exact_counts)
    if split is not None:
        candidate=split_moments(a,c,split,Y,cap,step)
        bounds=[min(v,w) for v,w in zip(bounds,candidate)]
    if truncated:
        bounds=[min(v,w) for v,w in zip(bounds,truncated_moments(a,c,Y,cap,step))]
    return bounds


def debit(a,c,Y,cap,min_cap,mesh=2000,exact_counts=True,split=None,truncated=False):
    assert min_cap<cap
    step=Q(1,mesh)
    distribution=angular(c,Y,min_cap+1,cap,step)
    moments=companion_bounds(a,c,Y,cap,step,exact_counts,split,truncated)
    return sum(v*(moments[i]+moments[i+1]) for i,v in enumerate(distribution))


def sum_debit(a,c,Y,cap,sum_cap,mesh=2000,exact_counts=True,split=None,truncated=False):
    """On orders <= cap, orient by N_m - slope*Omega(m) for each slope."""
    assert cap<=sum_cap<2*cap
    step=Q(1,mesh)
    first=sum_cap+1-cap
    rows={r:angular(c,Y,r,r,step) for r in range(first,cap+1)}
    moments=companion_bounds(a,c,Y,cap,step,exact_counts,split,truncated)
    def coefficient(i):
        return moments[max(0,min(cap+1,i))]
    best=None
    for h in range(65):
        slope=Q(h,8)
        cost=Q(0)
        for r,row in rows.items():
            other_min=sum_cap+1-r
            for i,mass in enumerate(row):
                t=i+slope*(other_min-r)
                cost+=mass*(coefficient(t.__ceil__())+coefficient(t.__floor__()+1))
        if best is None or cost<best[0]:
            best=cost,slope
    return best


def one_corner_debit(a,c,Y,cap,min_cap,mesh=2000,exact_counts=True,split=None,truncated=False):
    """Remove both-high cells, and also the designated cell (cap,min_cap)."""
    assert 0<min_cap<cap
    step=Q(1,mesh)
    rows={r:angular(c,Y,r,r,step) for r in range(min_cap,cap+1)}
    moments=companion_bounds(a,c,Y,cap,step,exact_counts,split,truncated)
    bad=[(r,s) for r in rows for s in rows
         if min(r,s)>min_cap or (r==cap and s==min_cap)]
    lower_v={r:min(s for x,s in bad if x==r) for r in {x for x,_ in bad}}
    lower_u={s:min(r for r,x in bad if x==s) for s in {x for _,x in bad}}
    def coefficient(i):
        return moments[max(0,min(cap+1,i))]
    best=None
    for h in range(65):
        slope=Q(h,8)
        for offset in (Q(0),Q(1,2),Q(-1,2),Q(1),Q(-1),Q(3,2),Q(-3,2)):
            cost=Q(0)
            for strict,lows,sign in ((False,lower_v,1),(True,lower_u,-1)):
                for r,other_min in lows.items():
                    for i,mass in enumerate(rows[r]):
                        t=i+slope*(other_min-r)+sign*offset
                        cost+=mass*coefficient(t.__floor__()+1 if strict else t.__ceil__())
            if best is None or cost<best[0]:
                best=cost,slope,offset
    return best


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for s in ('a','c','Y'):
        p.add_argument('--'+s,type=Q,required=True)
    p.add_argument('--cap',type=int,required=True)
    target=p.add_mutually_exclusive_group(required=True)
    target.add_argument('--min-cap',type=int)
    target.add_argument('--sum-cap',type=int)
    target.add_argument('--one-corner',type=int)
    p.add_argument('--mesh',type=int,default=2000)
    p.add_argument('--moments-only',action='store_true')
    p.add_argument('--split',type=Q)
    p.add_argument('--truncate',action='store_true')
    p.add_argument('--max-fee',type=Q)
    v=p.parse_args()
    if v.one_corner is not None:
        cost,slope,offset=one_corner_debit(v.a,v.c,v.Y,v.cap,v.one_corner,v.mesh,
                                          not v.moments_only,v.split,v.truncate)
        print('ordering slope and offset',slope,offset)
    elif v.sum_cap is None:
        cost=debit(v.a,v.c,v.Y,v.cap,v.min_cap,v.mesh,not v.moments_only,v.split,v.truncate)
    else:
        cost,slope=sum_debit(v.a,v.c,v.Y,v.cap,v.sum_cap,v.mesh,not v.moments_only,v.split,v.truncate)
        print('ordering slope',slope)
    print('joint high-companion upper numerator over 10^12',(cost*10**12).__ceil__(),float(cost))
    if v.max_fee is not None:
        assert cost<v.max_fee
