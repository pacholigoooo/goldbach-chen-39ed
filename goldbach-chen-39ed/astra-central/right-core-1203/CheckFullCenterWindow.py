"""Certified finite lower counts on every original n in a specified window."""

import argparse
from collections import Counter, defaultdict
from functools import cache
from math import gcd, isqrt

import numpy as np


WHEELS = ((4,347,647), (10,353,653), (16,347,647), (22,353,653), (28,347,647))


@cache
def primes_to(bound):
    flags = bytearray(b'\x01') * (bound+1)
    flags[:2] = b'\0\0'
    for p in range(2,isqrt(bound)+1):
        if flags[p]:
            flags[p*p::p] = bytes((bound-p*p)//p+1)
    return tuple(p for p in range(2,bound+1) if flags[p])


def first_at_least(n, residue, modulus):
    return n + (residue-n) % modulus


def prime_flags(start, step, length, primes):
    assert length > 0 and start > 1
    flags = bytearray(b'\x01') * length
    last = start + (length-1)*step
    assert primes[-1]**2 > last
    for p in primes:
        if p*p > last:
            break
        if step % p == 0:
            if start % p == 0:
                flags[:] = bytes(length)
                if start == p:
                    flags[0] = 1
                return flags
            continue
        i = -start * pow(step,-1,p) % p
        if start + step*i == p:
            i += p
        if i < length:
            flags[i::p] = bytes((length-1-i)//p+1)
    return flags


def pack(flags):
    packed = np.packbits(np.frombuffer(flags,dtype=np.uint8), bitorder='little')
    return int.from_bytes(packed.tobytes(),'little')


def factors(n, primes):
    result = []
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            result.append(p)
            n //= p
    if n > 1:
        result.append(n)
    return result


def rights(scale, through, qclass, primes):
    # The extra six on each end works on A and B, and also keeps q+6 in I.
    start = first_at_least(5*through//6+7, qclass, 1050)
    length = (7*scale//8-6-start)//1050 + 1
    uoff, voff = (8,2) if qclass in (347,647) else (2,8)
    lists = [prime_flags(start,1050,length,primes), prime_flags(start+6,1050,length,primes),
             prime_flags((start+uoff)//5,210,length,primes)]
    out = []
    for i in range(length):
        if not all(row[i] for row in lists):
            continue
        q = start + 1050*i
        vf = factors(q+voff,primes)
        labels = (q,q+6,5,(q+uoff)//5,*vf)
        if len(vf) <= 2 and len(set(labels)) == len(labels):
            out.append((q,labels))
    return out


def left_mask(start, stop, cutoff, primes):
    length = (stop-start)//30+1
    labels = [p for p in primes if 7 <= p <= cutoff]
    assert start > cutoff**2 and gcd(start*(start+2),30) == 1
    good = prime_flags(start+2,30,length,primes)
    for ell in labels:
        i = -(start+2) * pow(30,-1,ell) % ell
        if i < length:
            quotients = prime_flags((start+30*i+2)//ell,30,(length-1-i)//ell+1,primes)
            # At a shared index with another small label the quotient is
            # composite on both passes, since here p+2 exceeds cutoff^2.
            good[i::ell] = quotients
    result = pack(good) & pack(prime_flags(start,30,length,primes))
    return result,length,labels


def every(length, step, first):
    if first >= length:
        return 0
    count = (length-1-first)//step+1
    return ((((1 << (count*step))-1)//((1 << step)-1)) << first)


def positions(bits):
    for j,byte in enumerate(bits.to_bytes((bits.bit_length()+7)//8,'little')):
        while byte:
            low = byte & -byte
            yield 8*j + low.bit_length()-1
            byte -= low


def direct(n, candidates, primes, threshold):
    hits = 0
    for q, labels in candidates:
        p = n-q
        if len(factors(p,primes)) != 1:
            continue
        co = factors(p+2,primes)
        if len(co) <= 2 and len(set((*labels,p,*co))) == len(labels)+1+len(co):
            hits += 1
            if hits == threshold:
                break
    return hits


def verify_row(row, choices, nlo, nhi, left, start_p, stocks, primes, threshold, audit, below):
    start = first_at_least(nlo,row,30)
    length = (nhi-start)//30+1
    if length <= 0:
        return Counter(),0
    mask = (1 << length)-1
    replacement = (2,4) if row in (4,16,28) else (1,3)
    alt = sum(every(length,7,(a-start)*pow(30,-1,7)%7) for a in replacement)
    passed = [0]*threshold
    suspect = set()
    left_bits, p_length, hlist = left
    hmax = hlist[-1]
    for qclass, route in zip(choices,(mask ^ alt,alt)):
        by_small = defaultdict(list)
        for q, labels in stocks[qclass]:
            small = [ell for ell in labels if 7 <= ell <= hmax]
            assert len(small) <= 1
            by_small[small[0] if small else 1].append((q,labels))
        for small, group in by_small.items():
            bits = left_bits
            if small > 1:
                pos = -(start_p+2)*pow(30,-1,small)%small
                bits &= ~every(p_length,small,pos)
            for q,labels in group:
                shift, rem = divmod(start-q-start_p,30)
                assert rem == 0 and 0 <= shift and shift+length <= p_length
                hit = (bits >> shift) & route
                for k in reversed(range(1,threshold)):
                    passed[k] |= hit & passed[k-1]
                passed[0] |= hit
                for ell in labels:
                    if ell <= hmax:
                        continue
                    # On the bulk left mask p, and (p+2)/h with h=1 or
                    # an allowed small prime, are the only remaining labels.
                    danger = [q+ell, q+ell-2]
                    danger.extend(q+h*ell-2 for h in hlist if nlo <= q+h*ell-2 <= nhi)
                    for n in danger:
                        if start <= n <= nhi and (n-start)%30 == 0:
                            suspect.add((n-start)//30)
    missing = mask ^ passed[-1]
    weak = missing.bit_count()
    if audit:
        candidates = range(length)
    else:
        # All unflagged bulk counts already consist of genuine witnesses.
        candidates = sorted(suspect | set(positions(missing)))
    histogram = Counter({threshold:length})
    for i in candidates:
        n = start+30*i
        qclass = choices[int(n%7 in replacement)]
        count = direct(n,stocks[qclass],primes,threshold)
        if audit and i not in suspect:
            assert count >= sum((v >> i)&1 for v in passed)
        if count < threshold:
            histogram[threshold] -= 1
            histogram[count] += 1
            if below is not None:
                below.append((n,count))
    return histogram,weak


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('X',type=int)
    parser.add_argument('--through',type=int)
    parser.add_argument('--threshold',type=int,default=2)
    parser.add_argument('--small',type=int,default=127)
    parser.add_argument('--span',type=int,default=180_000_000)
    parser.add_argument('--slice',nargs=2,type=int)
    parser.add_argument('--audit',action='store_true')
    parser.add_argument('--bisect',action='store_true',help='Recheck subthreshold targets on each half of the scale interval')
    args = parser.parse_args()
    x = args.X
    through = x if args.through is None else args.through
    nlo,nhi = args.slice or (x+x//2+1,2*through)
    assert 1_000_000 <= x <= through and x+x//2 < nlo <= nhi <= 2*through and args.threshold >= 1
    assert 5*through//6+7+1050 < 7*x//8-6
    assert 11 <= args.small <= 1000 and args.span > 0
    primes = primes_to(2*isqrt(2*through+100)+100)
    stocks = {w: rights(x,through,w,primes) for w in sorted({w for _,a,b in WHEELS for w in (a,b)})}
    print('scale',x,through,'right stock', {w:len(v) for w,v in stocks.items()},flush=True)
    assert all(stocks.values())
    sides = [labels[4:] for group in stocks.values() for _,labels in group]
    if x == 2_000_000_000 and through <= 2_040_000_000:
        assert min(v[0] for v in sides)**250 > through**23
        assert max(v[0] for v in sides if len(v)==2)**50000 < x**24999
    histogram = Counter()
    below = [] if args.bisect else None
    by_row = {row:Counter() for row,_,_ in WHEELS}
    for lo in range(nlo,nhi+1,args.span):
        hi = min(nhi,lo+args.span-1)
        lefts = {}
        for row,q1,q2 in WHEELS:
            pc = (row-q1)%30
            if pc not in lefts:
                start_p = first_at_least(lo-7*x//8-31,pc,30)
                lefts[pc] = (start_p,left_mask(start_p,hi-5*through//6+31,args.small,primes))
            start_p,left = lefts[pc]
            hist,weak = verify_row(row,(q1,q2),lo,hi,left,start_p,stocks,primes,args.threshold,args.audit,below)
            by_row[row].update(hist)
            histogram.update(hist)
            print(lo,hi,'row',row,'bulk below threshold',weak,'certified',dict(sorted(hist.items())),flush=True)
    expected = (nhi-first_at_least(nlo,4,6))//6+1
    assert sum(histogram.values()) == expected
    print('total by row', {row:dict(sorted(h.items())) for row,h in by_row.items()})
    print('total',dict(sorted(histogram.items())),'targets',expected,flush=True)
    if args.bisect:
        assert x < through
        middle = (x+through)//2
        for low,high in ((x,middle),(middle,through)):
            extra = {w:rights(low,high,w,primes) for w in stocks}
            for n,count in below:
                row = n%30
                _,q1,q2 = next(r for r in WHEELS if r[0]==row)
                replace = n%7 in ((2,4) if row in (4,16,28) else (1,3))
                stock = extra[q2 if replace else q1]
                if not (low+low//2 < n <= 2*high):
                    continue
                actual = direct(n,stock,primes,len(stock)+1)
                assert actual >= args.threshold, (n,low,high,actual)
                print('subthreshold target',n,'common count',count,'half',low,high,'count',actual)
        print('verified lower bound',args.threshold,'for every original target at every integer scale',x,through)


if __name__ == '__main__':
    main()
