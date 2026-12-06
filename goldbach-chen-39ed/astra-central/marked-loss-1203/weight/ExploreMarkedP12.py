"""Explore a true split marker with equal strengthened companion cutoffs."""
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys
import numpy as np

BASE=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(BASE/"evening-1202"),str(BASE/"odd-supply-1203")]
from MixedBuchstabCertificate import UNIT,certify
from Chen39CompanionInverseCertificate import companion_tails,tail_multiplier

D=Q(".49998")


@cache
def switch(a,b):
    one=np.linspace(float(a),float(b),1001)
    zero=np.linspace(float(b),1/3,1001)
    return (np.trapezoid(np.log((1-one-float(b))/float(b))/(one*(1-one)),one)
            +2*np.trapezoid(np.log((1-2*zero)/zero)/(zero*(1-zero)),zero)
            +max(0,float(1-a-3*b))**3/float(36*a*b**3))


def explore():
    mesh=2000
    itop=mesh//6
    arange=range(184,263,4)
    startmark=range(570,647,6)
    report=[]
    for c,C in ((Q(i,2000),Q(j,2000)) for i in range(7,13) for j in range(i,min(i+3,15))):
        tag=C+Q(".0001")
        level=D-tag
        tails=companion_tails(c,Q(1,500),27)
        keep={i:None for i in arange}
        certify(C,mesh,D,Q(itop,mesh),keep=keep,other_c=c)
        for i in arange:
            a=Q(i,mesh)
            u,l=keep[i]
            last=(level*mesh).__floor__()
            js=np.arange(i,max(startmark),dtype=np.int64)
            forward=float(l[last])/UNIT
            marks=np.r_[0,np.cumsum(u[last-js-1]*np.log((js+1)/js)/(2*UNIT))]
            fee=float(C/c*(tail_multiplier(a,c,c,D*(1-tag))*tails[12]/(1-tag)
                      +tail_multiplier(a,c,c,D-tag)*tails[13])/2)
            for j in startmark:
                b=Q(j,mesh)
                tr=float(1.781073*a/(level-2*(c+C)))*switch(a,b)
                base=forward-marks[j-i]-tr
                row=(base-fee,base,fee,float(c),float(C),float(a),float(b))
                report.append(row)
        print(c,C,max(row for row in report if row[3:5]==(float(c),float(C))),flush=True)
    print("overall",*sorted(report,reverse=True)[:12],sep="\n")



@cache
def forward_row(c,C,a,mesh):
    return certify(C,mesh,D,a,other_c=c)


def verify(c,C,a,mark,top,mesh=5000):
    """Outward arithmetic for the named sample; a negative value is no lower supply."""
    from CheckColoredBuchstab import switch_integrals
    from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI,log_interval

    degree=D-top
    u,l=forward_row(c,C,a,mesh)
    level=(degree*mesh).__floor__()
    start,end=int(a*mesh),int(mark*mesh)
    forward=Q(int(l[level]),UNIT)
    marks=sum(Q(int(u[level-j-1]),2*UNIT)*log_interval(Q(j+1,j),terms=4)[1]
              for j in range(start,end))
    inverse=TIGHT_EULER_HI*a*switch_integrals(a,mark)/(degree-2*(c+C))
    tails=companion_tails(c,Q(1,1600),32)
    marked=C/c*tail_multiplier(a,c,c,D*(1-top))*tails[12]/(2*(1-top))
    other=C/c*tail_multiplier(a,c,c,D-top)*tails[13]/2
    units=10**12
    outs=((units*forward).__floor__(),(units*marks).__ceil__(),
          (units*inverse).__ceil__(),(units*marked).__ceil__(),(units*other).__ceil__())
    print("strict c C a mark tag_hi",c,C,a,mark,top,"base, mark, inverse, marked tail, other tail",
          *outs,"lower inventory bound",outs[0]-sum(outs[1:]),flush=True)
    marked13=C/c*tail_multiplier(a,c,c,D*(1-top))*tails[13]/(2*(1-top))
    mixed=outs[0]-sum(outs[1:3])-outs[-1]-(units*marked13).__ceil__()
    harmonic=log_interval(top/C)[0]/2
    original_ratio=Q(".092")*Q(".0033")*Q(".0035")/(a*c*C)
    print("strict marked P13; opposite P12 (1e-12), physical original unit",
          mixed,(max(0,mixed)*harmonic*original_ratio).__floor__(),flush=True)


if __name__=="__main__":
    if "--strict" in sys.argv:
        for c in map(Q,(".0038",".004",".0042")):
            verify(c,c,Q(".092"),Q(".300"),c+Q(".0001"))
    elif "--tagwidth" in sys.argv:
        c=Q(".0036")
        for hi in map(Q,(".0037",".0038",".0039",".0040",".0041",".0042",".0043")):
            verify(c,c,Q(".092"),Q(".300"),hi,mesh=10000)
    elif "--mixed" in sys.argv:
        for c in map(Q,(".0036",".0037",".0038",".0039",".0040")):
            verify(c,c,Q(".092"),Q(".300"),c+Q(".0001"),mesh=10000)
    else:
        explore()







