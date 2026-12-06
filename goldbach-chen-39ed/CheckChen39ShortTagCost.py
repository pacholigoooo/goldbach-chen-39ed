"""A signed witness lower bound using only short one- and two-prime divisor tags."""

from math import isqrt
import sys

import numpy as np

from CheckChen39SharedLeft import chen_table


def physical_costs(limit):
    primes, chen = chen_table(limit+4)
    short = np.flatnonzero(primes[:isqrt(limit)+1])
    prime_debit = np.zeros(limit+1, dtype=np.int16)
    companion = prime_debit.copy()
    for factor in map(int, short):
        # Distinct short prime factors suffice for primality. For a companion
        # count each occurrence strictly below sqrt(m); count a prime square once.
        prime_debit[factor*factor::factor] += 1
        companion[factor*factor] += 1
        power = factor
        while power <= limit:
            first = (factor*factor//power+1)*power
            companion[first::power] += 1
            power *= factor
    p2small = set()
    for i, factor in enumerate(short):
        for other in short[i:]:
            d = int(factor)*int(other)
            if d*d >= limit:
                break
            p2small.add(d)
    for d in p2small:
        companion[d*d+d::d] += 1
    # Independent truth table, including every repeated-prime case.
    p2 = np.asarray(primes[:limit+1]).copy()
    all_primes = np.flatnonzero(p2)
    for i, factor in enumerate(short):
        end = all_primes.searchsorted(limit // factor, side="right")
        p2[factor*all_primes[i:end]] = True
    assert np.array_equal(prime_debit[2:] == 0, primes[2:limit+1])
    assert np.array_equal(companion[2:] <= 1, p2[2:])
    assert not np.any(companion[2:] == 2)
    return primes, chen, prime_debit, companion


def low_tests(primes, limit, cutoff):
    rem = np.arange(limit+1, dtype=np.int32)
    seen = np.zeros(limit+1, dtype=np.uint8)
    for factor in map(int,np.flatnonzero(primes[:cutoff+1])):
        power = factor
        while power <= limit:
            rem[power::power] //= factor
            seen[power::power] += 1
            power *= factor
    low_prime = (seen == 0) | ((seen == 1) & (rem == 1))
    low_p2 = seen + (rem > 1) <= 2
    tagged_composite = (seen > 0) & ~low_prime
    return low_prime, low_p2, tagged_composite.astype(np.int16)


def certify(scale, cutoffs):
    limit = 2*scale+10
    primes, chen, center, comp = physical_costs(limit)
    qstart, qend = 5*scale//6+1, 7*scale//8
    right = np.arange(qstart+(5-qstart)%6, qend+1, 6)
    right = right[np.isin(right%30, [17,23])]
    branch_a = (right%30 == 17)
    u = (right+np.where(branch_a,8,2))//5
    v = right+np.where(branch_a,2,8)
    right_centers = center[right]+center[right+6]+center[u]
    right_debit = 3*right_centers+comp[v]
    true_right = chen[right] & chen[right+6]
    assert np.array_equal(right_debit < 3, true_right)
    low = scale+scale//2+1
    targets = np.arange(low+(16-low)%30,2*scale+1,30)
    direct = sum(chen[targets-q].astype(np.int32) for q in right[true_right])
    print("X, targets, true rights, actual successes, actual representations",
          scale,len(targets),int(true_right.sum()),int((direct>0).sum()),int(direct.sum()))
    for cutoff in cutoffs:
        low_prime, low_p2, tag = low_tests(primes,limit,cutoff)
        lf = low_prime[:-2] & low_p2[2:]
        rf = low_prime[right] & low_prime[right+6] & low_prime[u] & low_p2[v]
        # Multiply the score by 6 so all debits are integers. A known proper
        # factor removes the unit already paid by every eligible semiprime.
        companion_cost = (comp-tag)*(2+tag)
        left_debit = 6*center[:-2]+companion_cost[2:]
        right_debit = 6*right_centers+companion_cost[v]
        blocks = np.zeros((16,len(targets)),dtype=np.int64)
        for q,debit in zip(right[rf],right_debit[rf]):
            p = targets-q
            idx = (q-qstart)*len(blocks)//(qend-qstart+1)
            blocks[idx] += lf[p]*(6-debit-left_debit[p])
        results = []
        for count in (1,4,16):
            totals = blocks.reshape(count,16//count,-1).sum(axis=1)
            lower = np.maximum((totals+5)//6,0).sum(axis=0)
            assert np.all(lower <= direct)
            results.append((int((lower>0).sum()),int(lower.sum())))
        print("cutoff, right candidates, (targets, representations) for 1/4/16 bins",
              cutoff,int(rf.sum()),results)


if __name__ == "__main__":
    certify(int(sys.argv[1]),tuple(map(int,sys.argv[2:])) or (13,31,61,113))

