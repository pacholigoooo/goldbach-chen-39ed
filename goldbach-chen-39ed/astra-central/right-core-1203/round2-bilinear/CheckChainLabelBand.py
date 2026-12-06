"""Reprice rank ten when every low factor lies below a given upper exponent."""

import argparse
import json
import sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parent / "evening-1202"))
from JointHighCompanions import UNITS, log_up, pack, unpack


def gap_angles(end, rank=10, middle_start=Q(".0245")):
    c, b, y, step = map(Q, (".0045", ".0245", ".0815", ".00025"))
    assert c < end < b
    assert b <= middle_start < y and ((middle_start-c)/step).denominator == 1
    free = rank-1
    stop = (1-rank*c)//step
    weights = [log_up(c+i*step,c+(i+1)*step) for i in range(stop+1)]
    width = ((sum(weights)**free).bit_length()+8)//8
    modulus = 1 << (8*width*(stop+1))
    bands = [(c,end),(middle_start,y),(y,Q(1))]
    powers, windows = [], []
    for lo,hi in bands:
        start = int((lo-c)/step)
        last = min(stop+1, ((hi-c)/step).__ceil__())
        pieces = weights[start:last]
        if pieces and hi<c+last*step:
            pieces[-1] = log_up(c+(last-1)*step,hi)
        base = pack([0]*start+pieces,width)
        powers.append([pow(base,n,modulus) for n in range(free+1)])
        windows.append((max(0,((1-hi-free*c)/step).__ceil__()-free),
                        min(stop,((1-lo-free*c)/step).__floor__())))
    mass = [[Q(0)]*(rank+1-l) for l in range(rank+1)]
    high_part = [[Q(0)]*(rank+1-l) for l in range(rank+1)]
    for l in range(free+1):
        for i in range(free-l+1):
            counts = (l,i,free-l-i)
            poly = powers[0][l]*powers[1][i]%modulus*powers[2][counts[2]]%modulus
            row = unpack(poly,width,stop+1)
            denom = UNITS**free*factorial(l)*factorial(i)*factorial(counts[2])
            for k,(lo,hi) in enumerate(windows):
                if lo <= hi:
                    value = Q(sum(row[lo:hi+1]),denom)
                    mass[l+(k==0)][i+(k==1)] += value
                    if k==2:
                        high_part[l][i] += value
    if rank==9:
        # The omitted-coordinate contributions are weighted by that
        # coordinate's logarithmic exponent; their sum has weight one.
        for l,row in enumerate(mass):
            for i,old in enumerate(row):
                lower = 1-l*end-i*y
                if lower>0:
                    row[i]=min(old,high_part[l][i]/lower)
    return [[(x*10**18).__ceil__() for x in row] for row in mass]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("end",type=Q)
    parser.add_argument("--min-low",type=int,default=2)
    args = parser.parse_args()
    cert = json.loads((ROOT/"CompanionChainCertificate.json").read_bytes())
    whole = json.loads((ROOT.parent/"evening-1202"/"Total21Cells.json").read_bytes())
    all_ten = whole["mother_upper"][whole["orders"].index(10)]
    excluded = gap_angles(args.end)
    before = cert["numerator"]
    by_low = [0]*11
    for l,m,entries in cert["groups"]:
        prices = {(side,rank,i):v for side,rank,i,_,_,v in entries}
        for side, own in enumerate((l,m)):
            if own < 2:
                continue
            for i in range(11-own):
                bad = cert["split_mother"]["10"][own][i]
                # Original good upper equals the whole angular cell. Changing
                # its subset only matters when the bad endpoint costs more.
                assert cert["split_mother"]["110"][own][i] == all_ten[own][i]
                increase = min(all_ten[own][i]-bad,excluded[own][i])
                diff = max(0,prices[side,10,i]-prices[side,110,i])
                by_low[own] += (1 if l==m else 2)*increase*diff
    den = 10**36
    pre = 8640275888+1249175349+4398674542+1439253
    for threshold in range(max(2,args.min_low),11):
        added = sum(by_low[threshold:])
        print("minimum low count",threshold,"extra debit / 1e36",added,
              "net floor / 1e12",pre-((before+added)*10**12+den-1)//den)


if __name__ == "__main__":
    main()
