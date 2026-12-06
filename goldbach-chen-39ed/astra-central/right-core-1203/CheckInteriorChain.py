"""Pay an interior true label on the chain while preserving the raw order sum."""

import argparse
import json
import sys
from fractions import Fraction as Q
from pathlib import Path


HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE/'round2-weight'), str(HERE/'round2-bilinear')]
from CheckOrderedCompanions import boundary_angles
from CheckChainLabelBand import gap_angles


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--end',type=Q,default=Q('.0065'))
    args = parser.parse_args()
    chain = json.loads((HERE/'CompanionChainCertificate.json').read_bytes())
    caps = json.loads((HERE.parent/'evening-1202'/'Total21Cells.json').read_bytes())
    original = caps['mother_upper'][caps['orders'].index(10)]
    gap = gap_angles(args.end)
    delta = [0]*11
    prices = {}
    for l,m,items in chain['groups']:
        tab = {(side,r,i):value for side,r,i,_,_,value in items}
        for side in (0,1):
            own,other = (l,m) if side==0 else (m,l)
            for (arm,r,i),value in tab.items():
                if arm == side:
                    prices[side,r,own,i,other] = value
                    if l != m:
                        prices[1-side,r,own,i,other] = value
            if own < 2:
                continue
            for i in range(11-own):
                bad = chain['split_mother']['10'][own][i]
                assert chain['split_mother']['110'][own][i] == original[own][i]
                inc = min(original[own][i]-bad,gap[own][i])
                extra = max(0,tab[side,10,i]-tab[side,110,i])
                delta[own] += (1 if l==m else 2)*inc*extra
    refunds = []
    for r in (11,12):
        saved = 0
        for (l1,i1),(l2,i2),overlap in boundary_angles(r,4000):
            for side in (0,1):
                for other in range(13):
                    first = prices.get((side,r,l1,i1,other),0)
                    second = prices.get((side,r,l2,i2,other),0)
                    saved += overlap*min(first,second)
        refunds.append(saved)
    print('unsplit boundary refunds / 1e36',refunds,flush=True)
    # All numerators below 1e12 are rounded outwards before summation. The
    # first line is the full physical P2 main companion, including the endpoint.
    pre = 22_867_123_418 - 9_750_209_408 + 1_249_175_349
    for lo in (2,3,4):
        numerator = chain['numerator']+sum(delta[lo:])-sum(refunds)
        fee = -(-numerator//10**24)
        print('minimum low count',lo,'fee upper and net lower / 1e12',fee,pre-fee,flush=True)


if __name__ == '__main__':
    main()
