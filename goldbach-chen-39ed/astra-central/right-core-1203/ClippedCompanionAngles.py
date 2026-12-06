"""Clip the last prime's actual angular interval inside each product grid box."""

import argparse
import json
import sys
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from pathlib import Path


HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent / 'evening-1202'))
from JointHighCompanions import UNITS, log_up, pack, unpack


GRID = 4000
SCALE = 10**18
PRE = 22_867_123_418 - 9_750_209_408 + 1_249_175_349


@cache
def irwin_hall(n,x):
    x = Q(x)
    if x <= 0:
        return Q(0)
    if x >= n:
        return Q(1)
    return sum((-1)**j*comb(n,j)*(x-j)**n for j in range(x.__floor__()+1))/factorial(n)


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i,k-1):
                yield (i,*rest)


def clip_row(row,n,t,lo,hi,delta):
    start = max(0,t-hi-n)
    end = min(len(row)-1,t-lo)
    full_start = max(start,t-hi)
    full_end = min(end,t-lo-n)
    total = Q(sum(row[full_start:full_end+1])) if full_start <= full_end else Q(0)
    for k in range(start,end+1):
        if full_start <= k <= full_end:
            continue
        fraction = irwin_hall(n,Q(t-lo-k)+delta)-irwin_hall(n,Q(t-hi-k))
        assert 0 <= fraction <= 1
        total += row[k]*fraction
    return total


def angles(rank,bands):
    # All exponents below are integer multiples of 1/GRID. The last index
    # records which original low/middle/high class contains this interval.
    assert all(0 < lo < hi <= GRID and 0 <= color <= 2 for lo,hi,color in bands)
    assert all(left[1] <= right[0] for left,right in zip(bands,bands[1:]))
    c = bands[0][0]
    n = rank-1
    stop = GRID-rank*c
    mass = [[Q(0)]*(rank-low+1) for low in range(rank+1)]
    if stop < 0:
        return [[0 for _ in row] for row in mass]
    weights = [log_up(Q(c+j,GRID),Q(c+j+1,GRID)) for j in range(stop+1)]
    width = ((sum(weights)**n).bit_length()+8)//8
    modulus = 1 << (8*width*(stop+1))
    powers = []
    for lo,hi,_ in bands:
        first, last = lo-c,min(hi-c,stop+1)
        base = pack([0]*first+weights[first:last],width)%modulus if first < last else 0
        seq = [1]
        for _ in range(n):
            seq.append(seq[-1]*base%modulus)
        powers.append(seq)
    for counts in compositions(n,len(bands)):
        poly = 1
        den = UNITS**n
        delta = Q(0)
        by_color = [0,0,0]
        for degree,seq,(lo,_,color) in zip(counts,powers,bands):
            poly = poly*seq[degree]%modulus
            den *= factorial(degree)
            delta += degree * Q(lo+1,8*lo*lo)
            by_color[color] += degree
        raw = unpack(poly,width,stop+1)
        t = GRID - n*c
        for lo,hi,color in bands:
            value = clip_row(raw,n,t,lo,hi,delta)/den
            mass[by_color[0]+(color==0)][by_color[1]+(color==1)] += value
    return [[(x*SCALE).__ceil__() for x in row] for row in mass]


def band_set(minimum,low_end=98):
    return [(max(lo,minimum),hi,k) for lo,hi,k in [(18,low_end,0),(98,326,1),(326,GRID,2)]
            if max(lo,minimum)<hi]


def make_table(filename,cut):
    assert 18 < cut <= 80
    data = {'mesh':GRID,'low_end':cut,'units':SCALE,'rows':{}}
    jobs = [(str(r),r,band_set(18)) for r in (10,11,12)]
    jobs.extend([('bad9',9,band_set(180)),('bad10',10,band_set(80)),
                 ('missing_interior',10,band_set(18,cut))])
    for name,r,bands in jobs:
        data['rows'][name] = angles(r,bands)
        print('computed',name,flush=True)
    filename.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf-8')
    return data


def charge(data):
    base = json.loads((HERE.parent/'evening-1202'/'Total21Cells.json').read_bytes())
    cert = json.loads((HERE/'CompanionChainCertificate.json').read_bytes())
    assert data['mesh']==GRID and data['units']==SCALE and 18<data['low_end']<=80
    fresh = data['rows']
    all_old = dict(zip(base['orders'],base['mother_upper']))
    fees = [0,0,0,0]
    for l,m,items in cert['groups']:
        prices = {(side,r,i):price for side,r,i,_,_,price in items}
        times = 1 if l==m else 2
        for side,own in enumerate((l,m)):
            for (arm,r,i),price in prices.items():
                if arm!=side or r>=100 or price==0 and r!=10:
                    continue
                if r <= 8:
                    assert price==0
                    continue
                if r==9:
                    upper = min(cert['restricted_mother']['9'][own][i], fresh['bad9'][own][i])
                    for j in range(len(fees)):
                        fees[j] += times*upper*price
                    continue
                full = min(all_old[r][own][i],fresh[str(r)][own][i])
                if r != 10:
                    for j in range(len(fees)):
                        fees[j] += times*full*price
                    continue
                good = prices[side,110,i]
                if own < 2:
                    for j in range(len(fees)):
                        fees[j] += times*full*price
                    continue
                bad = min(fresh['bad10'][own][i],cert['split_mother']['10'][own][i])
                extra = fresh['missing_interior'][own][i]
                for j,threshold in enumerate((2,3,4,11)):
                    bad_upper = min(full,bad+(extra if own>=threshold else 0))
                    fees[j] += times*(full*good+bad_upper*max(0,price-good))
    for fee,threshold in zip(fees,(2,3,4,11)):
        upper = -(-fee//10**24)
        print('rank ten; minimum low count',threshold,'fee / 1e36',fee,
              'fee upper and net lower / 1e12',upper,PRE-upper,flush=True)
    return fees


def reflow(data, minimum_low, output=None, budget=PRE):
    from CheckCompanionOrderFrontier import layer,solve_cell
    read = lambda path: json.loads(path.read_bytes())
    old = read(HERE.parent/'evening-1202'/'Total21Cells.json')
    chain = read(HERE/'CompanionChainCertificate.json')
    sharp = read(HERE/'SharpCompanionCaps.json')
    buch = read(HERE/'BuchstabCaps.json')
    all_old = dict(zip(old['orders'],old['mother_upper']))
    fresh = data['rows']
    pair_min = lambda a,b: [[min(x,y) for x,y in zip(u,v)] for u,v in zip(a,b)]
    other = pair_min(old['other_upper'],sharp['other_upper'])
    masses = {r:pair_min(all_old[r],fresh[str(r)]) for r in (10,11,12)}
    full = masses[10]
    masses[9] = pair_min(chain['restricted_mother']['9'],fresh['bad9'])
    bad = pair_min(chain['split_mother']['10'],fresh['bad10'])
    masses[10] = [[v if l<2 else min(v,bad[l][i]+(fresh['missing_interior'][l][i] if l>=minimum_low else 0))
                   for i,v in enumerate(row)] for l,row in enumerate(full)]
    masses[110] = [[0 if l<2 else v for v in row] for l,row in enumerate(full)]
    def forbidden(r,s,l,m,i,j):
        return layer('chain:90,40',r,s,l,m,i,j)
    result = checks = 0
    groups = []
    for l in range(13):
        for m in range(l,13):
            details = [] if output else None
            fee,count = solve_cell(masses,other,sorted(masses),12,l,m,forbidden,
                                   sharp['other_exact'],[sharp['orders'],buch['orders']],
                                   certificate=details,extra_states=[110],full_masses={10:full})
            result += (1 if l==m else 2)*fee
            checks += count
            if output:
                groups.append([l,m,details])
    upper = -(-result//10**24)
    print('new cover, minimum low count',minimum_low,'cells',checks,'fee / 1e36',result,
          'fee upper and net lower before the ninth-order debit / 1e12',upper,budget-upper,flush=True)
    if output:
        certificate = {'raw_cap':12,'total_cap':21,'end':data['low_end'],
                       'minimum_low':minimum_low,'groups':groups,'fee':result,'cells':checks}
        output.write_text(json.dumps(certificate,separators=(',',':'))+'\n',encoding='utf-8')
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table',type=Path)
    parser.add_argument('--generate',type=int,metavar='LOW_END_IN_UNITS_OF_1_4000')
    parser.add_argument('--reflow',type=int,metavar='MINIMUM_LOW_COUNT')
    args = parser.parse_args()
    if args.generate is not None:
        table = make_table(args.table,args.generate)
    else:
        table = json.loads(args.table.read_bytes())
    charge(table)
    if args.reflow is not None:
        reflow(table,args.reflow)
