"""Exact directed covers of the labelled cells of the two actual companions."""

import argparse
import json
from fractions import Fraction
from functools import cache
from math import factorial
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1] / "evening-1202"
sys.path.insert(0, str(BASE))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from CompanionCover import min_cut


@cache
def exact_middle_table():
    """Full low and middle labels followed by a rough remainder at exponent Y."""
    from JointHighCompanions import D, UNITS, inverse_upper, log_up, pack, unpack
    a,c,B,Y,step = map(Fraction, (".092",".0045",".0245",".0815",".00025"))
    cap=12
    grid = []
    for lo,hi in ((c,B),(B,Y)):
        n = int((hi-lo)/step)
        grid.append([log_up(lo+i*step,lo+(i+1)*step) for i in range(n)])
    width = ((sum(map(sum,grid))**cap).bit_length()+8)//8
    powers = []
    for grid_row in grid:
        b = pack(grid_row,width)
        powers.append([b**k for k in range(cap+1)])
    rows = []
    for m in range(cap+1):
        row = []
        for h in range(cap-m+1):
            if m*B+h*Y+Fraction(1,10000)>=D:
                row.append(None)
                continue
            length = 1+m*(len(grid[0])-1)+h*(len(grid[1])-1)
            coeffs = unpack(powers[0][m]*powers[1][h],width,length)
            total=0
            for d,v in enumerate(coeffs):
                if v:
                    rem=D-m*c-h*B-(d+m+h)*step
                    total += v*(UNITS*inverse_upper(a,c,rem,Y)).__ceil__()
            value=Fraction(total,UNITS**(m+h+1)*factorial(m)*factorial(h))
            row.append((value*10**18).__ceil__())
        rows.append(row)
    return rows


def row_prices(m, ranks, old, exact, conditional, cap):
    """Upper prices for each exact middle count and each suffix actually needed."""
    suffix=list(old[m])
    single=suffix[:-1]
    if exact is not None:
        single=[min(a,b) if b is not None else a for a,b in zip(single,exact[m])]
    if conditional:
        lowest=cap+1
        for j in reversed(range(len(single))):
            rank=ranks[j]
            lowest=min(lowest,rank)
            if rank>cap:
                single[j]=0
            for table in conditional:
                for level in range(7,min(cap,rank)+1):
                    group=table.get(str(level))
                    if group is None:
                        continue
                    value=group["exact"][m][j]
                    if value is not None:
                        single[j]=min(single[j],value)
                    if m<len(group["unrestricted"]) and group["unrestricted"][m] is not None:
                        single[j]=min(single[j],group["unrestricted"][m])
                for level in range(7,min(cap,lowest)+1):
                    group=table.get(str(level))
                    if group and m<len(group["unrestricted"]) and group["unrestricted"][m] is not None:
                        suffix[j]=min(suffix[j],group["unrestricted"][m])
            suffix[j]=min(suffix[j],single[j]+suffix[j+1])
        for j in range(1,len(suffix)):
            suffix[j]=min(suffix[j],suffix[j-1])
    return suffix,single


def solve_cell(masses, other_cost, orders, cap, low1, low2, forbidden, exact=None,
               conditional=(), certificate=None, extra_states=(), full_masses=None):
    """Min-cut on suffix thresholds, with all capacities in exact integer units."""
    nodes = {}
    suffix = {}
    required = []
    lowest = {}
    states=[*range(1,cap+1),*extra_states]
    for r in states:
        for s in states:
            for i in range(r%100-low1+1):
                for j in range(s%100-low2+1):
                    if forbidden(r,s,low1,low2,i,j):
                        required.append((r,s,i,j))
                        for key,opp in (((0,r,i,j),s),((1,s,j,i),r)):
                            lowest[key]=min(lowest.get(key,cap+1),opp%100)
    use_single=exact is not None or bool(conditional)
    prices={}
    costs = []
    for side, (own, other) in enumerate(((low1, low2), (low2, low1))):
        for r in orders:
            for i, mass in enumerate(masses[r][own] if own <= r%100 else []):
                ranks=[lowest.get((side,r,i,j),cap+1) for j in range(cap-other+1)]
                cost,one=row_prices(other,ranks,other_cost,exact,conditional,cap)
                prices[side,r,i]=cost,one
                for j in range(cap - other + 1):
                    key = (side, r, i, j)
                    new = len(nodes)+len(suffix)+2
                    nodes[key] = new
                    if use_single:
                        vertex=suffix[key]=new+1
                        debit=one[j]
                        costs.append((vertex,new,mass*debit) if side==0 else (new,vertex,mass*debit))
                    else:
                        vertex = new
                    diff = mass * (cost[j] - cost[j + 1])
                    assert diff >= 0
                    costs.append((0, vertex, diff) if side == 0 else (vertex, 1, diff))
    infinite = 1 + sum(cost for _, _, cost in costs)
    grid = suffix if use_single else nodes
    for (side, r, i, j), source in grid.items():
        dest = grid.get((side, r, i, j + 1))
        if dest is not None:
            costs.append((dest, source, infinite) if side == 0 else (source, dest, infinite))
    for r,s,i,j in required:
        left=nodes.get((0,r,i,j))
        right=nodes.get((1,s,j,i))
        if left is None and right is None:
            raise ValueError("The event requires an additional mother order")
        costs.append((left if left is not None else 0,right if right is not None else 1,infinite))
    cut = min_cut(len(nodes) + len(suffix) + 2, costs)
    thresholds = {}
    charge={}
    fee = 0
    for side, (own, other) in enumerate(((low1, low2), (low2, low1))):
        for r in orders:
            for i, mass in enumerate(masses[r][own] if own <= r%100 else []):
                chosen = [j for j in range(cap - other + 1)
                          if cut[grid[side, r, i, j]] == bool(side)]
                h = chosen[0] if chosen else cap - other + 1
                assert chosen == list(range(h, cap - other + 1))
                covered=set(chosen)
                cost,one=prices[side,r,i]
                unit_cost=cost[h]
                if use_single:
                    for j in range(h):
                        if cut[nodes[side,r,i,j]] == bool(side):
                            unit_cost+=one[j]
                            covered.add(j)
                fee+=mass*unit_cost
                charge[side,r,i]=unit_cost
                if certificate is not None:
                    extra=sorted(j for j in covered if j<h)
                    certificate.append([side,r,i,h,extra,unit_cost])
                thresholds[side, r, i] = covered
    for r, s, i, j in required:
        assert j in thresholds.get((0,r,i), ()) or i in thresholds.get((1,s,j), ())
    if full_masses is not None:
        for side,own in ((0,low1),(1,low2)):
            for state in extra_states:
                rank=state%100
                if own<=rank:
                    for i,total_mass in enumerate(full_masses[rank][own]):
                        combined=masses[rank][own][i]+masses[state][own][i]
                        if combined>total_mass:
                            fee-=(combined-total_mass)*min(charge[side,rank,i],charge[side,state,i])
    return fee, len(required)


@cache
def peel_bound(rank,low,middle,remaining,drop):
    """Upper bound for the product of the shortest required factors, in log_X."""
    k=max(0,rank-remaining)
    if k>drop:
        return Fraction(2)
    if not k:
        return Fraction(0)
    c,b,y=map(Fraction,(".0045",".0245",".0815"))
    large=rank-low-middle
    if low*c+middle*b+large*y>=1:
        return Fraction(0)  # no physical point, since the coordinate is < X
    low_total=min(low*b,1-middle*b-large*y)
    if k<=low:
        return low_total*Fraction(k,low)
    middle_total=min(middle*y,1-low_total-large*y)
    if k<=low+middle:
        return low_total+middle_total*Fraction(k-low,middle)
    prefix=low_total+middle_total
    return prefix+(1-prefix)*Fraction(k-low-middle,large)


@cache
def restricted_smallest(rank,cutoff):
    """The failing (rank=k+1) mother has no prime factor at or below the peel bound."""
    from JointHighCompanions import angular
    from TwoBinCover import angular_cells
    c,B,Y,step=map(Fraction,(".0045",".0245",".0815",".00025"))
    assert c<cutoff<=Y and ((cutoff-c)/step).denominator==1
    rows=[[0]*(rank-l+1) for l in range(rank+1)]
    if cutoff<B:
        values=angular_cells(cutoff,B,Y,rank,step)
        for (l,i),value in values.items():
            rows[l][i]=(value*10**18).__ceil__()
    else:
        values=angular(cutoff,Y,rank,rank,step)
        rows[0]=[(value*10**18).__ceil__() for value in values]
    return rows


def layer(mode, r, s, l, m, i, j):
    state_r,state_s=r,s
    r,s=r%100,s%100
    if mode == "total21":
        return r + s > 21
    if mode == "min9":
        return min(r, s) >= 10
    if mode == "no10_11":
        return r + s > 21 or {r, s} == {10, 11}
    if mode == "no10_10":
        return r + s > 21 or r == s == 10
    if mode=="corner9_12":
        return r+s>21 or {r,s}=={9,12}
    if mode=="ordered12_9":
        return r+s>21 or (r,s)==(12,9)
    if mode=="ordered11_10":
        return r+s>21 or (r,s)==(11,10)
    if mode == "short12":
        return r+s > 21 or (r == 12 and l <= 1) or (s == 12 and m <= 1)
    if mode == "shortmix":
        return (r+s > 21 or (r == 12 and l <= 1) or (s == 12 and m <= 1)
                or ({r,s} == {10,11} and min(l,m) == 0))
    kind, _, digits = mode.partition(":")
    if digits:
        if kind=="chain":
            cap9,_=map(int,digits.split(","))
            def not_selected(state,rank,lo,mid):
                if rank<=8 or state>=100:
                    return False
                return rank>=10 or peel_bound(rank,lo,mid,8,1)>Fraction(cap9,2000)
            return r+s>21 or (not_selected(state_r,r,l,i) and not_selected(state_s,s,m,j))
        if kind=="peel":
            cap,drop,budget=map(int,digits.split(","))
            return r+s>21 or (
                state_r<100 and state_s<100 and
                min(peel_bound(r,l,i,cap,drop),peel_bound(s,m,j,cap,drop))>Fraction(budget,2000))
        k = int(digits)
        if kind == "lowmin":
            return r+s > 21 or (min(r,s) >= 10 and min(l,m) < k)
        if kind == "lowsum":
            return r+s > 21 or (min(r,s) >= 10 and l+m < k)
        if kind == "midmin":
            return r+s > 21 or (min(r,s) >= 10 and min(l+i,m+j) < k)
        if kind == "midsum":
            return r+s > 21 or (min(r,s) >= 10 and l+i+m+j < k)
        if kind == "globaltail":
            return r+s > 21 or (r >= 10 and r-l-i > k) or (s >= 10 and s-m-j > k)
        if kind == "pairtail":
            return r+s > 21 or (min(r,s) >= 10 and max(r-l-i,s-m-j) > k)
        if kind == "mintail":
            return r+s > 21 or (min(r,s) >= 10 and min(r-l-i,s-m-j) > k)
        if kind == "onebig":
            return r+s > 21 or min(r-l-i,s-m-j) > k
        if kind == "allbig":
            return r+s > 21 or max(r-l-i,s-m-j) > k
        if kind == "bigranks":
            return r+s > 21 or (r-l-i)+(s-m-j) > k
        if kind == "barelow":
            return r+s > 21 or min(r-l,s-m)>k
        if kind=="maxlow":
            return r+s>21 or max(r-l,s-m)>k
        if kind=="sumlow":
            return r+s>21 or r+s-l-m>k
    raise ValueError(mode)


def run(mode, show=False, exact_middle=False, paths=(), output=None, extra=False, smallest=False,
        smallpair=False, pair_step=None, single_split=False):
    data = json.loads((BASE / "Total21Cells.json").read_text(encoding="utf-8"))
    orders = data["orders"]
    masses = dict(zip(orders, data["mother_upper"]))
    if extra:
        added=json.loads(Path(__file__).with_name("ExtraCompanionAngles.json").read_text(encoding="utf-8"))
        assert added["units"]==data["units"]
        masses.update(zip(added["orders"],added["mother_upper"]))
        orders=sorted(masses)
    if smallest:
        # This rank never participates in the total-order debit with the cap 12.
        assert mode.startswith("peel:") and "+" not in mode
        k,drop,units=map(int,mode[5:].split(","))
        assert k+1+data["cap"]<=21 and drop>=1
        values=restricted_smallest(k+1,Fraction(units,2000))
        masses[k+1]=[[min(v,w) for v,w in zip(x,y)] for x,y in zip(masses[k+1],values)]
    extra_states=[]
    original_masses=None
    is_chain=mode.startswith("chain:")
    if is_chain:
        assert not smallest and not single_split and not smallpair
        units,one=map(int,mode[6:].split(","))
        rank=10
        k=8
        original_masses={rank:masses[rank]}
        cut=Fraction(one,2000)
        assert cut<=Fraction(".0245")
        narrow9=restricted_smallest(9,Fraction(units,2000))
        masses[9]=[[min(a,b) for a,b in zip(x,y)] for x,y in zip(masses[9],narrow9)]
        narrow10=restricted_smallest(10,cut)
        bad=[[min(a,b) for a,b in zip(x,y)] for x,y in zip(masses[10],narrow10)]
        good=[row.copy() for row in masses[10]]
        for l in (0,1):
            bad[l]=masses[10][l]
            good[l]=[0]*len(good[l])
        masses[10]=bad
        masses[110]=good
        extra_states.append(110)
        orders=sorted(masses)
    if single_split:
        assert not smallest and not smallpair and mode.startswith("peel:") and "+" not in mode
        k,drop,units=map(int,mode[5:].split(","))
        assert k==9 and drop==1
        rank=10
        original_masses={rank:masses[rank]}
        cut=Fraction(units,2000)
        lower=restricted_smallest(rank,cut)
        bad=[[min(a,b) for a,b in zip(x,y)] for x,y in zip(masses[rank],lower)]
        good=[row.copy() for row in masses[rank]]
        if cut<=Fraction(".0245"):
            good[0]=[0]*len(good[0])
        masses[rank]=bad
        masses[100+rank]=good
        extra_states.append(100+rank)
        orders=sorted(masses)
    if smallpair:
        from SmallDivisorAngles import two_small,joint_short_product
        assert smallest and drop>=2 and 9<k+2<=12
        cut=Fraction(units,4000)
        rank=k+2
        original_masses={rank:masses[rank]}
        tiny=max(Fraction(".0045"),2*cut-Fraction(".0245"))
        bad,_=two_small(rank,cut,tiny,True)
        good=[row.copy() for row in masses[rank]]
        # Failing with two low primes forbids any prime below 2*cut-B.
        # In a cell with fewer than two low primes, this particular success
        # criterion never applies, so the whole cell goes into the bad part.
        for lo in (0,1):
            bad[lo]=masses[rank][lo]
            good[lo]=[0]*len(good[lo])
        if pair_step:
            full_bad=joint_short_product(rank,2*cut,pair_step)
            bad=[[min(a,b) for a,b in zip(old,fresh)] for old,fresh in zip(bad,full_bad)]
            good=[row.copy() for row in masses[rank]]
        # State 100+r has two true factors <=X^(budget/2); it meets the peel predicate.
        for state,values in ((k+2,bad),(100+k+2,good)):
            masses[state]=values
        extra_states.append(100+k+2)
        orders=sorted(masses)
    cap = data["cap"]
    other_cost=data["other_upper"]
    tables=[json.loads(Path(p).read_text(encoding="utf-8")) for p in paths]
    conditional=[table["orders"] for table in tables]
    exact = exact_middle_table() if exact_middle else None
    for table in tables:
        assert table["units"]==data["units"]
        if "other_upper" in table:
            other_cost=[[min(a,b) for a,b in zip(x,y)] for x,y in zip(other_cost,table["other_upper"])]
        if "other_exact" in table:
            exact=table["other_exact"] if exact is None else [
                [(a if b is None else b if a is None else min(a,b)) for a,b in zip(x,y)]
                for x,y in zip(exact,table["other_exact"])]
    fees = []
    checks = 0
    rules = mode.split("+")
    symmetric=not any(rule.startswith("ordered") for rule in rules)
    def forbidden(r, s, l, m, i, j):
        return any(layer(rule,r,s,l,m,i,j) for rule in rules)
    certificates=[]
    for l in range(cap + 1):
        for m in range(l if symmetric else 0,cap+1):
            witness=[] if output else None
            fee, count = solve_cell(masses, other_cost, orders, cap, l, m, forbidden,exact,
                                    conditional,witness,extra_states,original_masses)
            if output:
                certificates.append([l,m,witness])
            multiplicity=2 if symmetric and l!=m else 1
            fees.append((Fraction(fee*multiplicity, data["units"]**2), l, m))
            checks += count
    total = sum(row[0] for row in fees)
    pre = Fraction(8640275888 + 1249175349 + 4398674542 + 1439253, 10**12)
    print(mode, "checks", checks, "fee", (total*10**12).__ceil__(),
          "net", ((pre-total)*10**12).__floor__(), "units 1e-12", flush=True)
    if show:
        for cost, l, m in sorted(fees, reverse=True)[:12]:
            print("low counts", l, m, "cost", round(float(cost), 9))
    if output:
        payload=dict(mode=mode,prices=[Path(x).name for x in paths],exact=exact_middle,extra=extra,
                     smallest=smallest,smallpair=smallpair,single_split=single_split,
                     pair_step=str(pair_step or ""),
                     groups=certificates,den=data["units"]**2,
                     numerator=int(total*data["units"]**2))
        if smallest or is_chain:
            payload["restricted_mother"]={str(k+1):masses[k+1]}
        if smallpair or single_split or is_chain:
            payload["split_mother"]={str(rank):masses[rank],str(100+rank):masses[100+rank]}
        Path(output).write_text(json.dumps(payload,separators=(",",":"))+"\n",encoding="utf-8")
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("modes", nargs="+")
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--exact-middle",action="store_true")
    parser.add_argument("--prices",action="append",default=[])
    parser.add_argument("--write")
    parser.add_argument("--extra",action="store_true")
    parser.add_argument("--smallest",action="store_true")
    parser.add_argument("--smallpair",action="store_true")
    parser.add_argument("--pair-step",type=Fraction)
    parser.add_argument("--single-split",action="store_true")
    args = parser.parse_args()
    assert len(args.modes)==1 or args.write is None
    assert not args.pair_step or args.smallpair
    for mode in args.modes:
        run(mode, args.show,args.exact_middle,args.prices,args.write,args.extra,args.smallest,
            args.smallpair,args.pair_step,args.single_split)
