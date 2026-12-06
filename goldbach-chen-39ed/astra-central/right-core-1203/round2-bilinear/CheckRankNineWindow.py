"""Rebuild the chain cover with a lower endpoint on the rank-nine prime label."""

import argparse
import json
import sys
from fractions import Fraction as Q
from math import factorial

from CheckChainLabelBand import ROOT, gap_angles

sys.path.insert(0,str(ROOT))
from CheckCompanionOrderFrontier import peel_bound, row_prices, solve_cell
from JointHighCompanions import UNITS, log_up


def load(path):
    return json.loads(path.read_bytes())


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cutoff",type=Q)
    parser.add_argument("--reflow",action="store_true")
    args=parser.parse_args()
    orig=load(ROOT.parent/"evening-1202"/"Total21Cells.json")
    extra=load(ROOT/"ExtraCompanionAngles.json")
    chain=load(ROOT/"CompanionChainCertificate.json")
    sharp=load(ROOT/"SharpCompanionCaps.json")
    buch=load(ROOT/"BuchstabCaps.json")
    masses={}
    for t in (orig,extra):
        masses.update(zip(t["orders"],t["mother_upper"]))
    full10=masses[10]
    new=gap_angles(args.cutoff,9,Q(".045"))
    restricted=chain["restricted_mother"]["9"]
    # For l=0 the old and new physical failure events agree; for l>0
    # every failed point has all its low factors in (c,cutoff] and
    # all its middle factors in (.045,Y].
    for l,row in enumerate(new):
        previous=masses[9][l] if l else restricted[l]
        new[l]=[min(v,w) for v,w in zip(row,previous)]
    masses[9]=new
    for k,v in chain["split_mother"].items():
        masses[int(k)]=v
    other=[[min(v,w) for v,w in zip(x,y)] for x,y in zip(orig["other_upper"],sharp["other_upper"])]

    def fails(r,l,i):
        if r==9:
            return l>0 or peel_bound(9,l,i,8,1)>Q(".045")
        return 10<=r<=12

    def required(r,s,l,m,i,j):
        return r%100+s%100>21 or (fails(r,l,i) and fails(s,m,j))

    if not args.reflow:
        # The old endpoint prices are conditioned on the OLD opposing ranks.
        # Cover new failures separately, always with an actual gap rank-9 mother.
        # Each of two new rank-9 failures pays half; a new failure opposite
        # an old failure pays in full, with the old endpoint's stronger rank.
        price=chain["numerator"]
        extra_fee=0
        for l in range(1,10):
            for m in range(13):
                bounds=[]
                for old_only in (False,True):
                    ranks=[]
                    for j in range(13-m):
                        ranks.append(min((r for r in range(max(1,m+j),13) if fails(r,m,j)
                                          and not (old_only and r==9 and m>0)),default=13))
                    suffix,single=row_prices(m,ranks,other,sharp["other_exact"],
                                             [sharp["orders"],buch["orders"]],12)
                    cost=min(suffix[h]+sum(single[:h]) for h in range(len(suffix)))
                    bounds.append(cost)
                # If the opposite side is itself a NEW failure, mark all m
                # genuine low primes; after removal every other factor is > X^.045.
                # Formula inverse_upper's elementary weak and strong branches.
                c,a,upper=map(Q,(".0045",".092",".045"))
                radius=(Q(".49998")-m*args.cutoff)/2
                e=Q("1.782")
                assert radius>a+upper
                kernel=c/upper*(e*c/(radius-a-upper)+2*e**2*a*c/(radius-upper)**2)/2
                logarithm=Q(log_up(c,args.cutoff),UNITS)
                double=(10**18*kernel*logarithm**m/factorial(m)).__ceil__() if 1<=m<=9 else 0
                all_cost,old_cost=bounds
                extra_fee+=sum(masses[9][l])*(old_cost+min(all_cost,old_cost+double))
        price+=extra_fee
        print("cutoff",args.cutoff,"separate new fee / 1e36",extra_fee,
              "net floor / 1e12",14366089359-(price+10**24-1)//10**24)
        return

    price=checks=0
    for l in range(13):
        for m in range(l,13):
            fee,n=solve_cell(masses,other,sorted(masses),12,l,m,required,
                             sharp["other_exact"],[sharp["orders"],buch["orders"]],
                             extra_states=[110],full_masses={10:full10})
            price+=(1 if l==m else 2)*fee
            checks+=n
    ceiled=(price+10**24-1)//10**24
    print("cutoff",str(args.cutoff),"cells",checks,"fee / 1e36",price,
          "net floor / 1e12",14366089359-ceiled)


if __name__=="__main__":
    main()
