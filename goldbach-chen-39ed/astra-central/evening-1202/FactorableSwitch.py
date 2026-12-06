"""Outward Type II fees with a two-factor upper linear sieve on q=t-6."""

import argparse
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "weight-part"))
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, TIGHT_EULER_LO, log_interval
from Chen39TightDHR import dhr_envelopes

EPS=Q(1,100000)
LOW=Q(1,100000)
D=Q(24999,50000)


@cache
def side_models():
    mesh,units=32000,10**14
    _,F,_,_=dhr_envelopes(mesh=mesh,scale=units,end=14)
    return tuple((Q(i,8),8*TIGHT_EULER_HI**2*Q(F[i*mesh//8],units))
                 for i in range(32,113))


def positive_level(nlo,nhi):
    # A factorization QP with P<=X^e and Q<=X^(theta-e) works on a box.
    # Keep slack for physical and dyadic endpoints and the theorem epsilon.
    delta=min((nlo-Q(2,5)-10*EPS)*Q(5,22),
              (Q(3,5)-nhi-10*EPS)*Q(5,12))
    if delta<=0:
        return None
    theta=Q(1,2)+delta
    lower=max(theta+2*delta-nlo+2*EPS,theta+nhi-1+2*EPS)
    upper=(4-7*theta-15*EPS)/5
    assert lower<upper
    tag=(lower+upper)/2
    assert 7*theta+5*tag<4-10*EPS
    assert theta-tag+2*delta+EPS<nlo and nhi<1-theta+tag-EPS
    return theta,tag


@cache
def rate(a,c,nlo,nhi):
    params=positive_level(nlo,nhi)
    if params is None:
        return None
    theta,tag=params
    choices=[]
    for depth,F in side_models():
        q_level=theta-depth*c-LOW
        if tag<q_level:
            choices.append(2*TIGHT_EULER_HI*a*F/q_level)
    return min(choices,default=None)


def comparison(a,c,beta,L,bins=300,legacy=False):
    old_lo=2*TIGHT_EULER_LO*a/(D-4*c)
    def gain(nlo,nhi):
        new=rate(a,c,nlo,nhi)
        if legacy:
            from Chen39TripleSwitchLayers import layered_rate,parent_parameters
            prev=layered_rate(nlo,nhi,a,c,parent_parameters(retuned=True),
                              composite=True,continuous=True,retuned=True)
            # Compare upper bounds, using exact rational coefficients in both.
            previous=min(old_lo,prev)
        else:
            previous=old_lo
        return max(Q(0),previous-new) if new is not None else Q(0)
    term=Q(0)
    for i in range(32):
        lo=beta+(Q(1,2)-beta)*i/32
        hi=beta+(Q(1,2)-beta)*(i+1)/32
        term+=gain(1-hi,1-lo)*log_interval(hi*(1-lo)/(lo*(1-hi)))[0]
    triple=Q(0)
    start=Q(40334,100000) if legacy else Q(1,3)
    stop=1-a-L
    for j in range(bins):
        lo=start+(stop-start)*j/bins
        hi=start+(stop-start)*(j+1)/bins
        nlo=max(lo,1-hi,Q(1,2)); nhi=max(hi,1-lo)
        improvement=gain(nlo,nhi)/2
        xlo=max(a,1-2*lo)
        xhi=min(L,1-hi-L)
        if xlo<xhi and improvement>0:
            mass=(hi-lo)*log_interval(xhi*(1-lo-xlo)/(xlo*(1-lo-xhi)))[0]/(hi*(1-lo))
            triple+=improvement*mass
    return term,triple


def physical_band(a, c, first, last, bins):
    """Upper for the positive Möbius part on one whole sorted prime-pair band."""
    from Chen39TripleSwitchLayers import layered_rate, parent_parameters

    assert 0 < first < last <= Q(1, 2) and bins > 0
    ordinary_hi = 2*TIGHT_EULER_HI*a/(D-4*c)
    ordinary_lo = 2*TIGHT_EULER_LO*a/(D-4*c)
    fee = Q(0)
    improved = Q(0)
    versus_half = Q(0)
    for i in range(bins):
        lo = first + (last-first)*i/bins
        hi = first + (last-first)*(i+1)/bins
        mass_lo, mass_hi = log_interval(hi*(1-lo)/(lo*(1-hi)))
        old = layered_rate(1-hi, 1-lo, a, c, parent_parameters(retuned=True),
                           composite=True, continuous=True, retuned=True)
        new = rate(a, c, 1-hi, 1-lo)
        candidate = min(ordinary_hi, old)
        if new is not None:
            candidate = min(candidate, new)
            improved += max(0, min(ordinary_lo, old)-new)*mass_lo
        versus_half += max(0, ordinary_lo-candidate)*mass_lo
        fee += candidate*mass_hi
    return fee, improved, versus_half


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--a',type=Q,default=Q(105,1000))
    cli.add_argument('--c',type=Q,default=Q(22,10000))
    cli.add_argument('--L',type=Q,default=Q(291,1000))
    cli.add_argument('--beta',type=Q,default=Q(491,1000))
    cli.add_argument('--bins',type=int,default=512)
    cli.add_argument('--compare-legacy',action='store_true')
    cli.add_argument('--physical-band',type=Q,nargs=2,metavar=('FIRST','LAST'))
    args=cli.parse_args()
    a,c=args.a,args.c
    if args.physical_band is not None:
        fee, improvement, half = physical_band(a,c,*args.physical_band,args.bins)
        print('whole-band upper, denominator 10^12', (fee*10**12).__ceil__())
        print('savings against old layered and ordinary upper formulas, denominator 10^12',
              (improvement*10**12).__floor__(), (half*10**12).__floor__())
        raise SystemExit(0)
    for exponent in (Q(1,2),Q(51,100),Q(53,100),Q(55,100),Q(57,100),Q(59,100)):
        theta,tag=positive_level(exponent,exponent)
        print('mother,level,small modulus cap,coefficient',*(float(x) for x in
              (exponent,theta,tag,rate(a,c,exponent,exponent))),flush=True)
    term,triple=comparison(a,c,args.beta,args.L,bins=args.bins,legacy=args.compare_legacy)
    print('terminal, triple, combined',*(float(x) for x in (term,triple,term+triple)),flush=True)
