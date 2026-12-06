"""Measure the four true prime marginals and their common intersection on tagged rough stocks."""

from argparse import ArgumentParser
from array import array
from bisect import bisect_right
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt, log, prod

from CheckChen39RightStockWheel import RIGHT_CLASS, WHEEL, physical_stock, primes_through, wheel_prime_flags
from CheckChen39WheelPrefix import hit_tables


def isolation_counts(qs, patterns, modulus):
    occupancy = bytearray(modulus)
    excess = array("i", [0]) * modulus
    for q, mask in zip(qs, patterns):
        a = q % modulus
        if occupancy[a] < 2:
            occupancy[a] += 1
        excess[a] += mask.bit_count() - 3
    singletons = sum(value == 1 for value in occupancy)
    isolated_true = sum(mask == 15 and occupancy[q % modulus] == 1
                        for q, mask in zip(qs, patterns))
    lower = sum(value for value in excess if value > 0)
    assert isolated_true <= lower <= patterns.count(15)
    return singletons, isolated_true, lower


def collision_histogram(qs, tag, moduli, reference):
    """Count, for every rough point at once, how many moduli fail to isolate it."""
    if not qs:
        return [0] * (len(moduli) + 1)
    step = WHEEL * tag
    span, leftover = divmod(qs[-1] - qs[0], step)
    assert leftover == 0
    packed = bytearray(span // 8 + 1)
    for q in qs:
        index, leftover = divmod(q - qs[0], step)
        assert leftover == 0
        packed[index // 8] |= 1 << (index % 8)
    points = int.from_bytes(packed, "little")
    assert points.bit_count() == len(qs)
    planes = [0] * len(moduli).bit_length()
    for modulus in moduli:
        assert gcd(modulus, step) == 1
        neighbours = 0
        for shift in range(modulus, span + 1, modulus):
            neighbours |= (points << shift) | (points >> shift)
        collisions = points & neighbours
        if modulus in reference:
            assert len(qs) - collisions.bit_count() == reference[modulus]
        carry = collisions
        for i, old in enumerate(planes):
            if not carry:
                break
            planes[i], carry = old ^ carry, old & carry
        assert not carry
    histogram = []
    for count in range(len(moduli) + 1):
        matching = points
        for i, plane in enumerate(planes):
            matching &= plane if count & (1 << i) else ~plane
        histogram.append(matching.bit_count())
    assert sum(histogram) == len(qs)
    return histogram


def stocks_and_masks(x, extra_primes=(), isolation_primes=(), common_primes=()):
    base = (11,13,17)
    labels = (23,29,31,37,41,43)
    small_mod = prod(primes_through(107))
    lo, hi = 5*x//6, 7*x//8
    first = lo+1+(RIGHT_CLASS-lo-1)%WHEEL
    count = (hi-first)//WHEEL+1
    outside = [p for p in primes_through(isqrt(hi+8)) if WHEEL % p]
    prime_flags = [wheel_prime_flags(first,count,k,outside) for k in (0,6,8)]
    stocks = []
    isolation = {p: [0, 0, 0] for p in isolation_primes}
    histogram = [0] * (len(common_primes) + 1)
    for tag in labels:
        i0 = -(first+2)*pow(WHEEL,-1,tag) % tag
        v0 = (first+WHEEL*i0+2)//tag
        n = (count-1-i0)//tag+1
        pv = primes_through(isqrt((hi+2)//tag))
        vprime = wheel_prime_flags(v0,n,0,pv)
        qs, signatures = [], [0]*16
        patterns = bytearray()
        for j,i in enumerate(range(i0,count,tag)):
            q = first+WHEEL*i
            t, v = (q+8)//5, v0+WHEEL*j
            assert (q+2) == tag*v
            if gcd(q*(q+6)*t*v,small_mod) != 1:
                continue
            sig = prime_flags[0][i] | (prime_flags[1][i]<<1) | (prime_flags[2][i]<<2) | (vprime[j]<<3)
            signatures[sig] |= 1 << len(qs)
            qs.append(q)
            if isolation_primes:
                patterns.append(sig)
        reference = {}
        for p in isolation_primes:
            counts = isolation_counts(qs, patterns, p)
            isolation[p] = [a+b for a, b in zip(isolation[p], counts)]
            reference[p] = counts[0]
        if common_primes:
            by_label = collision_histogram(qs, tag, common_primes, reference)
            histogram = [a+b for a, b in zip(histogram, by_label)]
        stocks.append((hit_tables(qs,base+extra_primes),(1<<len(qs))-1,signatures))
    return base, stocks, isolation, histogram


def mean_product(cells):
    n = sum(cells)
    if n == 0:
        return Fraction(0)
    singles = [sum(c for mask,c in enumerate(cells) if mask & (1<<i)) for i in range(4)]
    return Fraction(prod(singles), n**3)


def interaction_orders(cells):
    n = sum(cells)
    if n == 0:
        return [Fraction(0)]*5
    singles = [sum(c for mask,c in enumerate(cells) if mask & (1<<i)) for i in range(4)]
    b = [Fraction(0)]*5
    for v in range(16):
        count = sum(c for mask,c in enumerate(cells) if mask & v == v)
        b[v.bit_count()] += count * prod(Fraction(singles[i],n) for i in range(4) if not v & (1<<i))
    out = [sum((-1)**(j-v)*comb(4-v,j-v)*b[v] for v in range(j+1)) for j in range(5)]
    assert out[1] == 0 and sum(out) == cells[15] and out[0] == mean_product(cells)
    # Direct centred-product check for each order, independent of the binomial regrouping.
    direct = [Fraction(0)]*5
    for mask,c in enumerate(cells):
        for subset in range(16):
            term = prod((Fraction(int(bool(mask & (1<<i))))-Fraction(singles[i],n)
                         if subset & (1<<i) else Fraction(singles[i],n)) for i in range(4))
            direct[subset.bit_count()] += c*term
    assert out == direct
    return out


def proper_margin_minimum(cells):
    """Smallest all-prime cell allowed by all four three-index tables."""
    step = min(value for mask, value in enumerate(cells) if mask.bit_count() % 2 == 0)
    adjusted = [value + (step if mask.bit_count() % 2 else -step)
                for mask, value in enumerate(cells)]
    assert min(adjusted) >= 0
    for omitted in range(4):
        bit = 1 << omitted
        for mask in range(16):
            if not mask & bit:
                assert adjusted[mask] + adjusted[mask | bit] == cells[mask] + cells[mask | bit]
    joints = [sum(value for mask, value in enumerate(cells) if mask & subset == subset)
              for subset in range(15)]
    alternating = sum((-1)**(subset.bit_count()+1) * count
                      for subset, count in enumerate(joints))
    pair_bounds = []
    for pair in range(15):
        if pair.bit_count() == 2:
            triples = [pair | bit for bit in (1, 2, 4, 8) if not pair & bit]
            pair_bounds.append(sum(joints[triple] for triple in triples) - joints[pair])
    assert adjusted[15] == max(0, alternating, *pair_bounds)
    return adjusted[15]


def audit_proper_margins(base, stocks, refine_prime=None):
    """Keep all exact right residues and all proper marginals at once."""
    forced_total = 0
    forced_by_target = [0] * prod(base)
    anchored_total = 0
    anchored_by_target = [0] * prod(base)
    target_rows = list(product(*(range(p) for p in base)))
    for tables, full, bins in stocks:
        # The two neighbouring forbidden pairs have just one common residue.
        atoms_by_prime = [[hit & tables[p][(r-2) % p] for r, hit in enumerate(tables[p])]
                          for p in base]
        for atoms in atoms_by_prime:
            assert sum(atom.bit_count() for atom in atoms) == full.bit_count()
        extra = ([hit & tables[refine_prime][(r-2) % refine_prime]
                  for r, hit in enumerate(tables[refine_prime])]
                 if refine_prime else [full])
        for residues in product(*(range(p) for p in base)):
            atom = full
            for values, r in zip(atoms_by_prime, residues):
                atom &= values[r]
            if not atom:
                continue
            forced, anchored = 0, 0
            for child in extra:
                subatom = atom & child
                if not subatom:
                    continue
                cells = [(subatom & flags).bit_count() for flags in bins]
                forced += proper_margin_minimum(cells)
                # The two quotient primes are fixed; q and q+6 occur only separately.
                count_uv = sum(cells[12:])
                count_uvq = cells[13] + cells[15]
                count_uvq6 = cells[14] + cells[15]
                anchored += max(0, count_uvq + count_uvq6 - count_uv)
            if not forced:
                continue
            assert anchored <= forced
            forced_total += forced
            anchored_total += anchored
            for i, target in enumerate(target_rows):
                if all((r-b) % p not in (0, 2) for r, b, p in zip(residues, target, base)):
                    forced_by_target[i] += forced
                    anchored_by_target[i] += anchored
    return ((forced_total, min(forced_by_target), max(forced_by_target)),
            (anchored_total, min(anchored_by_target), max(anchored_by_target)))


def run(x, check_proper=False):
    isolation_primes = ()
    common_primes = ()
    if check_proper:
        r = max(127, int(x / (22 * log(x)**3.5)))
        primes = primes_through(2*r)
        isolation_primes = tuple(primes[bisect_right(primes, r + j*r//4)] for j in range(4))
        assert len(set(isolation_primes)) == 4
        if x >= 10**11:
            common_primes = tuple(primes[bisect_right(primes, r + j*r//32)] for j in range(32))
            assert len(set(common_primes)) == 32 and set(isolation_primes) <= set(common_primes)
    base, stocks, isolation, histogram = stocks_and_masks(
        x, (19,) if check_proper else (), isolation_primes, common_primes)
    worst = None
    zero_reference = 0
    row_forced = []
    total = sum(full.bit_count() for _,full,_ in stocks)
    for bs in product(*(range(p) for p in base)):
        cells = []
        for tables,full,bins in stocks:
            kept = full
            for p,b in zip(base,bs):
                kept &= ~tables[p][b]
            cells.append([(kept & m).bit_count() for m in bins])
        if check_proper:
            row_forced.append(sum(proper_margin_minimum(vec) for vec in cells))
        reference = sum(mean_product(vec) for vec in cells)
        truth = sum(vec[15] for vec in cells)
        if reference == 0:
            assert truth == 0
            zero_reference += 1
            continue
        ratio = truth/reference
        if worst is None or ratio < worst[0]:
            worst = (ratio,bs,truth,reference,cells)
    ratio, bs, truth, reference, cells = worst
    orders = [sum(j) for j in zip(*[interaction_orders(vec) for vec in cells])]
    true_total = sum(bins[15].bit_count() for _,_,bins in stocks)
    prime_total = sum(sum(m.bit_count() for sig,m in enumerate(bins) if sig & 1) for _,_,bins in stocks)
    assert true_total == sum(any((q+2) % s == 0 for s in (23,29,31,37,41,43))
                             for q in physical_stock(x))
    if x == 10**11:
        assert (prime_total,true_total) == (15233,722)
    if x == 10**12:
        assert (total,prime_total,true_total,bs,truth) == (446627,139328,4989,(2,1,12),2249)
    if check_proper:
        print("prime modulus: isolated rough, isolated true, four-single lower:", isolation)
        if common_primes:
            assert sum(histogram) == total
            worst = max(i for i, value in enumerate(histogram) if value)
            print("32 preselected primes, minimum isolations per rough point, points at that minimum:",
                  len(common_primes) - worst, histogram[worst])
        forced, anchored = audit_proper_margins(base, stocks)
        print("scale, forced by exact right residues and all proper tables, target range:", x, forced)
        print("forced by the common quotient primes and two separate triples, target range:", anchored)
        fine, fine_anchored = audit_proper_margins(base, stocks, 19)
        assert all(after >= before for after, before in zip(fine, forced))
        assert all(after >= before for after, before in zip(fine_anchored, anchored))
        print("extra right residue mod 19, proper tables and common-quotient bounds:", fine, fine_anchored)
        print("extrema forced by target-level proper tables alone:", min(row_forced), max(row_forced))
        if x in (10**11, 10**12):
            assert max(row_forced) == 0
            expected = {10**11: ((722, 313, 722), (705, 308, 705)),
                        10**12: ((4987, 2248, 4987), (3612, 1608, 3612))}
            assert (fine, fine_anchored) == expected[x]
    return total, prime_total, true_total, zero_reference, bs, truth, reference, ratio, orders


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true", help="also verify the physical scale 10^12")
    parser.add_argument("--proper-margins", action="store_true",
                        help="also compute sharp joint lower bounds from all three-index tables")
    arguments = parser.parse_args()
    last_power = 12 if arguments.extended else 11
    for power in range(8, last_power+1):
        scale = 10**power
        total, prime, four, zero, bs, actual, ref, ratio, orders = run(scale, arguments.proper_margins)
        print(scale, "rough, q-prime, all-prime, zero-reference rows:",total,prime,four,zero)
        print("worst row, actual, reference, ratio:",bs,actual,float(ref),float(ratio))
        print("centred terms by order:",[round(float(v),6) for v in orders])
