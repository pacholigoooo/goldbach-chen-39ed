"""Verify the clipped two-rank certificate without running a cut algorithm."""

import argparse
import json
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

from VerifyCompanionFrontier import angular_rows, endpoint_prices, forbidden, peel_fails
from CheckInteriorBase import FORWARD,score


HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE/'round2-bilinear'))
from CheckChainLabelBand import gap_angles
from JointHighCompanions import UNITS,log_up


def read(path):
    return json.loads(path.read_bytes())


def nine_fee(base,tables):
    c,a,end,upper = map(Q,('.0045','.092','.005','.045'))
    original = read(HERE/'ExtraCompanionAngles.json')
    old = dict(zip(original['orders'],original['mother_upper']))[9]
    mass = gap_angles(end,9,upper)
    total = 0
    for l in range(1,10):
        size = sum(min(x,y) for x,y in zip(mass[l],old[l]))
        for m in range(13):
            prices = []
            for include_new in (False,True):
                ranks = []
                for j in range(13-m):
                    candidates = [r for r in (10,11,12) if m+j<=r]
                    if m+j<=9 and (m>0 and include_new or m==0 and peel_fails(9,m,j,(8,1,90))):
                        candidates.append(9)
                    ranks.append(min(candidates,default=13))
                single,tail = endpoint_prices(m,ranks,base,tables)
                prices.append(min(value+sum(single[:h]) for h,value in enumerate(tail)))
            rad = (Q('.49998')-m*end)/2
            assert rad > a+upper
            e = Q('1.782')
            k = c/(2*upper)*(e*c/(rad-a-upper)+2*e**2*a*c/(rad-upper)**2)
            dual = ((10**18)*k*Q(log_up(c,end),UNITS)**m/factorial(m)).__ceil__() if 1<=m<=9 else 0
            old_only,with_new = prices
            total += size*(old_only+min(with_new,old_only+dual))
    return total


def verify(cert,gap,clipped,grid,original_band):
    if 'rows' in gap:
        gap = {'mesh':gap['mesh'],'units':gap['units'],'end':gap['low_end'],
               'mass':gap['rows']['missing_interior']}
    old = read(HERE.parent/'evening-1202'/'Total21Cells.json')
    former = read(HERE/'CompanionChainCertificate.json')
    tables = [read(HERE/name) for name in ('SharpCompanionCaps.json','BuchstabCaps.json')]
    assert cert['minimum_low']==2 and cert['raw_cap']==12 and cert['total_cap']==21
    assert cert['end']==gap['end'] and 18<gap['end']<=80
    assert gap['mesh']==clipped['mesh']==4000 and clipped['units']==gap['units']==10**18
    fine = clipped['rows']
    usual = dict(zip(old['orders'],old['mother_upper']))
    def minimum(a,b,r):
        return [[min(x,y) for x,y in zip(v,w)] for v,w in zip(angular_rows(a,r),angular_rows(b,r))]
    mass = {r:minimum(usual[r],fine[str(r)],r) for r in (10,11,12)}
    mass[9] = minimum(former['restricted_mother']['9'],fine['bad9'],9)
    whole = mass[10]
    bad = minimum(former['split_mother']['10'],fine['bad10'],10)
    angular_rows(gap['mass'],10)
    mass[10] = [[v if l<2 else min(v,bad[l][i]+gap['mass'][l][i]) for i,v in enumerate(row)]
                for l,row in enumerate(whole)]
    mass[110] = [[0 if l<2 else v for v in row] for l,row in enumerate(whole)]
    states = list(range(1,13))+[110]
    groups = set()
    total = checked = 0
    for l,m,entries in cert['groups']:
        assert 0<=l<=m<=12 and (l,m) not in groups
        groups.add((l,m))
        edges = [(r,s,i,j) for r in states for s in states for i in range(r%100+1-l)
                 for j in range(s%100+1-m) if forbidden((8,1,90),r,s,l,m,i,j)]
        checked += len(edges)
        need = {}
        for r,s,i,j in edges:
            for key,side in (((0,r,i,j),s),((1,s,j,i),r)):
                need[key] = min(side%100,need.get(key,13))
        covered = {}
        cost = {}
        subtotal = 0
        for side,r,i,h,bonus,price in entries:
            own,other = (l,m) if side==0 else (m,l)
            key = (side,r,i)
            assert side in (0,1) and r in mass and key not in covered
            assert 0<=i<=r%100-own and 0<=h<=13-other
            assert bonus==sorted(set(bonus)) and all(0<=j<h for j in bonus)
            ranks = [need.get((*key,j),13) for j in range(13-other)]
            singleton,tail = endpoint_prices(other,ranks,old['other_upper'],tables)
            assert price == tail[h]+sum(singleton[j] for j in bonus)
            covered[key] = set(bonus).union(range(h,13-other))
            cost[key] = price
            subtotal += mass[r][own][i]*price
        for side,own in enumerate((l,m)):
            for i in range(11-own):
                least = min(cost.get((side,r,i),0) for r in (10,110))
                surplus = mass[10][own][i]+mass[110][own][i]-whole[own][i]
                subtotal -= max(0,surplus)*least
        for r,s,i,j in edges:
            assert j in covered.get((0,r,i),()) or i in covered.get((1,s,j),())
        total += (1 if l==m else 2)*subtotal
    assert groups=={(l,m) for l in range(13) for m in range(l,13)}
    assert checked==cert['cells']==39992 and total==cert['fee']
    extra = nine_fee(old['other_upper'],tables)
    assert extra==101021480751290601728790504737454
    net = score(grid,original_band) - (-(-(total+extra)//10**24))
    print('checked',checked,'cells; ten fee',total,'nine fee',extra,'net lower /1e12',net,flush=True)
    return net


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness',type=Path)
    parser.add_argument('gap',type=Path)
    parser.add_argument('--minimum',type=Q,default=Q('.000045681504'))
    parser.add_argument('--grid',type=int,choices=tuple(FORWARD),default=40000)
    parser.add_argument('--original-band',action='store_true')
    args=parser.parse_args()
    net = verify(read(args.witness),read(args.gap),read(HERE/'ClippedInteriorAngles.json'),args.grid,args.original_band)
    assert net >= args.minimum*10**12
