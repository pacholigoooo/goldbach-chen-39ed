"""Check one-axis cubic and same-parity fees on the fixed P12 gate."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from CheckJointChiEnvelope import C, D, R, coloured_price, floors, lg

DELTA = Q(".0225")
OLD_FEE = 106_323_599_649


def short_tag_price(mesh=2000):
    total = Q(0)
    for k in range((mesh*C).__floor__(), (mesh*DELTA).__ceil__()):
        lo, hi = max(C, Q(k,mesh)), min(DELTA, Q(k+1,mesh))
        total += (hi-lo) * coloured_price(D-hi,R,R)
    return total


def main():
    short_angle = lg((1-C)/(1-DELTA))
    long_angle = lg(2*(1-DELTA))+lg(Q(51,49))/2
    pp = coloured_price(D,R,R)
    short_free = short_tag_price()
    cubic = (short_angle*pp).__ceil__()
    same_parity = ((short_angle+2*long_angle)*short_free).__ceil__()
    opposite = (2*short_angle*pp).__ceil__()
    assert (cubic,same_parity,opposite)==(49_164_607_020,73_088_877_610,98_329_214_039)
    print("Units 1e-15; original, one-axis cubic, same parity, opposite parity")
    print(OLD_FEE,cubic,same_parity,opposite)
    print("One-axis cubic saving in the sufficient threshold:",OLD_FEE-cubic)
    stricter=[]
    for cutoff in (Q(1,3),Q(".49")):
        tail_angle=lg(2*(1-cutoff))+lg(Q(51,49))/2
        stricter.append((2*tail_angle*short_free).__ceil__())
    assert stricter==[32_120_745_625,4_155_473_371]
    print("Same parity plus at least one axis over the real cutoff 1/3 or .49:",
          *stricter)
    for cutoff in (DELTA,Q(".05"),Q(".075"),Q(".10"),Q(".15"),Q(".20"),R):
        price=sum(width*coloured_price(D,R,b) for b,width in floors(cutoff,200).items())
        print("one axis P^- >= X^cutoff",cutoff,(short_angle*price).__ceil__())


if __name__ == "__main__":
    main()


