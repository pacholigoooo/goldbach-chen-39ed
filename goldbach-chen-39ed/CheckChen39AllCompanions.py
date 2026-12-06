"""Outward integer scores for a single original representation, on every target row."""

from math import isqrt
import sys

import numpy as np

from CheckChen39SharedLeft import chen_table
from CheckChen39ShortTagCost import low_tests


UNIT = 3072  # divisible by six, for the earlier integer debit


def log_bounds(limit):
    """Integer enclosures for 4096 log_2(m) using its leading twelve bits."""
    base = 4096
    exact = np.array([0]+[(i**base).bit_length()-1 for i in range(1,2*base+1)])
    lo = np.zeros(limit+1,dtype=np.int32)
    hi = lo.copy()
    for shift in range(limit.bit_length()):
        start = 1 if shift == 0 else base << shift
        stop = min(limit+1,2*base << shift)
        if start >= stop:
            break
        idx = np.arange(start,stop,dtype=np.int64)
        bucket = idx >> shift
        lo[start:stop] = shift*base+exact[bucket]
        hi[start:stop] = shift*base+exact[bucket+(shift>0)]+1
    lo[:2] = 1
    hi[:2] = 1
    return lo,hi


def scores(limit,cutoff):
    prime,chen = chen_table(limit+5)
    lo,hi = log_bounds(limit)
    single = np.zeros(limit+1,dtype=np.int16)
    center, pairs, strict_pairs = single.copy(), single.copy(), single.copy()
    small_log_lo = np.zeros(limit+1,dtype=np.int32)
    small_log_hi, pair_log_lo = small_log_lo.copy(),small_log_lo.copy()
    least_known = small_log_lo.copy()
    short = list(map(int,np.flatnonzero(prime[:isqrt(limit)+1])))
    for i,p in enumerate(short):
        center[p*p::p] += 1
        if p <= cutoff:
            view = least_known[2*p::p]
            view[view==0] = p
        power = p
        while power <= limit:
            first = (p*p//power+1)*power
            single[first::power] += 1
            small_log_lo[first::power] += lo[p]
            small_log_hi[first::power] += hi[p]
            power *= p
        for q in short[i:]:
            d = p*q
            if d*d>limit:
                break
            pairs[d*d::d] += 1
            strict_pairs[d*d+d::d] += 1
            pair_log_lo[d*d::d] += lo[d]
    tagged = (least_known>0).astype(np.int16)
    rank = single+strict_pairs
    for p in short:
        rank[p*p] += 1
    fixed = UNIT-(UNIT//6)*(rank.astype(np.int32)-tagged)*(2+tagged)
    scaled_floor = lambda a,b: (UNIT*a.astype(np.int64))//b
    plus = UNIT*(1-single.astype(np.int32)-pairs)+2*scaled_floor(small_log_lo,hi)
    minus = (UNIT*(1-pairs.astype(np.int32))+scaled_floor(pair_log_lo,hi)
             +scaled_floor(-small_log_hi,lo))
    value = np.maximum(fixed,np.maximum(plus,minus)).astype(np.int32)
    # B=((4S-1)/3)^2, where S is the fraction of the logarithm supplied by
    # prime slots strictly below the square root. S belongs to [0,1/2] or {1}.
    precision = 4096
    slack_low = (precision*small_log_lo.astype(np.int64))//hi
    slack_high = -((-precision*small_log_hi.astype(np.int64))//lo)
    worst = np.maximum(np.abs(4*slack_low-precision),np.abs(4*slack_high-precision))
    upper_B = -((-UNIT*worst**2)//(9*precision**2))
    raw = UNIT*(1-pairs.astype(np.int32))-upper_B
    switched = np.where(pairs==0,UNIT-upper_B,UNIT*(1-pairs.astype(np.int32)))
    smooth = 4*slack_low>3*precision
    nonsmooth = 4*slack_high<3*precision
    switched[smooth] = 0
    gate = UNIT*(1-pairs.astype(np.int32))
    gate[~nonsmooth] = np.minimum(gate[~nonsmooth],0)
    gate[smooth] = 0
    marked = np.flatnonzero(least_known)
    quotient = marked//least_known[marked]
    value[marked] = np.maximum(value[marked],UNIT*(1-center[quotient].astype(np.int32)))
    low_prime,low_comp,_ = low_tests(prime,limit,cutoff)
    check = prime[:limit+1].copy()
    all_primes = np.flatnonzero(check)
    for i,p in enumerate(short):
        stop = all_primes.searchsorted(limit//p,side="right")
        check[p*all_primes[i:stop]] = True
    assert np.all(value[2:][~check[2:]]<=0) and np.all(value[2:]<=UNIT)
    assert np.all(value[2:][check[2:]]>=2*UNIT//3)
    for extra in (raw,switched,gate):
        assert np.all(extra[2:][~check[2:]]<=0) and np.all(extra[2:]<=UNIT)
    assert np.all(gate[2:][check[2:]]==UNIT)
    sharp_center = np.where(smooth,1,center).astype(np.int16)
    return chen,((center,UNIT-value),(center,UNIT-raw),(sharp_center,UNIT-switched),
                 (sharp_center,np.minimum(UNIT-value,UNIT-gate))),low_prime,low_comp


def certify(X,cutoff,kernel=0):
    chen,kernels,lp,lc = scores(2*X+10,cutoff)
    c,fee = kernels[kernel]
    first,last = 5*X//6+1,7*X//8
    q = np.arange(first+(5-first)%6,last+1,6)
    left_ok = lp[:-2]&lc[2:]
    right_ok = lp[q]&lp[q+6]&lc[q+2]&lc[q+8]
    assert np.all(right_ok[chen[q]&chen[q+6]])
    assert np.all(left_ok[np.flatnonzero(chen[:len(left_ok)])])
    q = q[right_ok]
    left_debit = UNIT*c[:-2].astype(np.int32)+fee[2:]
    right_debit = UNIT*(c[q]+c[q+6]).astype(np.int32)+fee[q+2]+fee[q+8]
    low = X+X//2+1
    n = np.arange(low+(4-low)%6,2*X+1,6)
    direct = np.zeros(len(n),dtype=np.int32)
    blocks = np.zeros((16,len(n)),dtype=np.int64)
    true_right = chen[q]&chen[q+6]
    for j,(v,rd) in enumerate(zip(q,right_debit)):
        p = n-v
        if true_right[j]:
            direct += chen[p]
        row = (v-first)*len(blocks)//(last-first+1)
        blocks[row] += left_ok[p]*(UNIT-rd-left_debit[p])
    print("X, cutoff, kernel, retained right, genuine right",X,cutoff,kernel,len(q),int(true_right.sum()))
    for mod in (None,16):
        which = np.ones(len(n),dtype=bool) if mod is None else n%30==mod
        print("target mod 30",mod,"size, direct successes, direct witnesses",
              int(which.sum()),int((direct[which]>0).sum()),int(direct[which].sum()))
        for parts in (1,4,16):
            total = blocks.reshape(parts,16//parts,-1).sum(axis=1)
            lower = np.maximum(0,(total+UNIT-1)//UNIT).sum(axis=0)
            assert np.all(lower<=direct)
            print("windows, certified targets, witnesses",parts,int((lower[which]>0).sum()),
                  int(lower[which].sum()))


if __name__=="__main__":
    certify(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 113,
            int(sys.argv[3]) if len(sys.argv)>3 else 0)
