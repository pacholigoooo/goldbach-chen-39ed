"""Outward coarse-left coefficients on the unchanged original companion band."""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
UNIT = 10**12
TAIL_UPPER = 9_750_209_408
PREFIX_LOWER = 1_249_175_349
TERMINAL_UPPER = 54_395_175
TERMINAL_SAVING = 1_439_253
FORWARD = {
    40000: (998_951_817_000,705_281_577_176,275_201_790_948,4_398_674_542),
    80000: (998_955_471_000,705_130_708_765,275_201_790_948,4_398_674_542),
    100000: (998_955_167_000,705_092_585_055,275_201_790_948,4_398_674_542),
}


def score(grid, retain_terminal):
    base,mark,switch,three = FORWARD[grid]
    net = base-mark-switch+three-TAIL_UPPER+PREFIX_LOWER
    return net-TERMINAL_UPPER+TERMINAL_SAVING if retain_terminal else net


def rebuild(grid,include_forward):
    sys.path[:0] = [str(HERE.parents[2]/'tools'),str(HERE.parent/'evening-1202'),
                    str(HERE.parent/'weight-part')]
    from CheckChen39GapSixStock import rough_certificate
    from Chen39CompanionInverseCertificate import companion_tail,tail_multiplier
    from Chen39InteriorExcisionCertificate import TIGHT_EULER_HI,log_interval
    from Chen39TripleSwitchLayers import savings
    from OrderedCompanionCertificate import gain
    a,c,d,L = map(Q,('.092','.0045','.49998','.302'))
    tail = companion_tail(c,13,step=Q(1,4000))*tail_multiplier(a,c,c,d)
    prefix = gain(a,c,L,12,9)
    terminal = 2*TIGHT_EULER_HI*a/(d-4*c)*log_interval((1-d)/d)[1]
    endpoint,three = savings(a,c,d,d,composite=True,mark_cut=L,continuous=True,retuned=True)
    assert (tail*UNIT).__ceil__() == TAIL_UPPER
    assert (prefix*UNIT).__floor__() == PREFIX_LOWER
    assert (terminal*UNIT).__ceil__() == TERMINAL_UPPER
    assert (endpoint*UNIT).__floor__() == TERMINAL_SAVING
    assert (three*UNIT).__floor__() == FORWARD[grid][3]
    if include_forward:
        actual = rough_certificate(c,a,L,grid,True)
        base,mark,switch,three_floor = FORWARD[grid]
        assert actual*UNIT >= base-mark-switch+three_floor


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--grid',type=int,choices=tuple(FORWARD),default=80000)
    parser.add_argument('--rebuild',action='store_true')
    parser.add_argument('--include-forward',action='store_true')
    args = parser.parse_args()
    if args.rebuild or args.include_forward:
        rebuild(args.grid,args.include_forward)
    print('grid',args.grid,'full P2 base',score(args.grid,False),
          'original beta=.49998 base',score(args.grid,True),'units 1e-12')
