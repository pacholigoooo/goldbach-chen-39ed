"""A real inert prime dividing u, with its entire modulus reserved before the sieve."""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import sys
import types

CENTRAL = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(CENTRAL/"evening-1202"))
from MixedBuchstabCertificate import certify, UNIT
from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI, concave_weighted_integral, log_interval

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--a", type=Q,default=Q(".092"))
    parser.add_argument("--mark", type=Q,default=Q(".299"))
    parser.add_argument("--r-upper", type=Q,default=Q(".0035"))
    parser.add_argument("--split", type=Q,default=Q(".008"))
    parser.add_argument("--inert",type=Q,default=Q(".0033"))
    parser.add_argument("--grid",type=int,default=10000)
    parser.add_argument("--hybrid",action="store_true")
    opt=parser.parse_args()
    a,cut,grid=opt.a,opt.mark,opt.grid
    d=Q(".49998")-opt.r_upper
    big,small=opt.split,opt.inert
    assert Q(".0033")<opt.r_upper<=big and small<=opt.r_upper and all((x*grid).denominator==1 for x in (a,cut,small,big))
    assert 0<a<cut<Q(1,3) and 4*cut>1
    if opt.hybrid:
        path=CENTRAL/"evening-1202"/"MixedHybridCertificate.py"
        source=path.read_text(encoding="utf-8")
        declaration="D=Q(24999,50000)"
        assert source.count(declaration)==2
        module=types.ModuleType("reduced_level_hybrid")
        module.__file__=str(path)
        exec(compile(source.replace(declaration,f"D=Q({d.numerator},{d.denominator})"),
                     str(path), "exec"),module.__dict__)
        bound,base=module.hybrid((big+small)/2,a,grid,(big,small))
        marks=sum(bound(d-Q(j+1,grid))/2*log_interval(Q(j+1,j),terms=4)[1]
                  for j in range(int(a*grid),int(cut*grid)))
    else:
        hi,lo=certify(big,grid,d,a,other_c=small)
        base=Q(int(lo[int(d*grid)]),UNIT)
        marks=sum(Q(int(hi[int(d*grid)-j-1]),2*UNIT)*log_interval(Q(j+1,j),terms=4)[1]
                  for j in range(int(a*grid),int(cut*grid)))
    one=concave_weighted_integral(lambda x:log_interval((1-x-cut)/cut)[1],
             lambda x:-1/(1-x-cut),a,cut,2048)
    none=concave_weighted_integral(lambda x:log_interval((1-2*x)/x)[1],
             lambda x:-2/(1-2*x)-1/x,cut,Q(1,3),512)
    four=max(Q(0),1-a-3*cut)**3/(36*a*cut**3)
    switch=TIGHT_EULER_HI*a/(d-2*(small+big))*(one+2*none+four)
    net=base-marks-switch
    print("level",d,"base, marks, switch, net (floors/ceilings in 1e-12)",
          (base*10**12).__floor__(),(marks*10**12).__ceil__(),(switch*10**12).__ceil__(),(net*10**12).__floor__())
    if net>0 and small==opt.r_upper:
        harmonic=log_interval(opt.r_upper/Q(".0033"))[0]/2
        print("unique inert label: mass floor in 1e-12",(net*harmonic*10**12).__floor__())

if __name__=="__main__":
    main()
