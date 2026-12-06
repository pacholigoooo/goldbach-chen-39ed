"""Verify tagged genuine right stocks simultaneously on one finite target wheel."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod

from CheckChen39RightStockWheel import RIGHT_CLASS, WHEEL, crt_projection, physical_stock, primes_through, wheel_prime_flags
from CheckChen39WheelPrefix import hit_tables


def run():
    base = (11, 13, 17)
    extra = (19,)
    labels = (23, 29, 31, 37, 41, 43)
    rights = physical_stock(10**11)
    stocks = {s: [q for q in rights if (q+2) % s == 0] for s in labels}
    assert len(set(q for qs in stocks.values() for q in qs)) == sum(map(len, stocks.values()))
    hit = {s:hit_tables(qs, base+extra+labels) for s,qs in stocks.items()}
    best = {t: [len(labels), Fraction(0)] for t in (1,5,10)}
    model_loss = []
    for bs in product(*(range(p) for p in base)):
        lower = {}
        masses = {}
        for s,qs in stocks.items():
            f = (1<<len(qs))-1
            for p,b in zip(base,bs):
                f &= ~hit[s][p][b]
            masses[s] = f.bit_count()
            # A living label s removes no member of its own stock at s.
            losses = [max((h&f).bit_count() for h in hit[s][p]) for p in extra+labels if p != s]
            lower[s] = masses[s] - sum(losses)
        prob = prod(Fraction(p-4-len({b,(b+2)%p} - {t%p for t in (0,-2,-6,-8)}),p-4)
                    for p,b in zip(base,bs))
        model_loss.append(sum(masses.values()) / prob)
        for threshold, info in best.items():
            robust = [s for s in labels if lower[s] >= threshold]
            info[0] = min(info[0],len(robust))
            info[1] += prod(Fraction(2,s) for s in robust)
    return ({s:len(qs) for s,qs in stocks.items()}, min(model_loss),
            {t:(card,prob/prod(base)) for t,(card,prob) in best.items()})


def compare_prime_mother():
    x = 10**11
    base = (11,13,17)
    labels = (23,29,31,37,41,43)
    lo, hi = 5*x//6, 7*x//8
    first = lo+1+(RIGHT_CLASS-lo-1) % WHEEL
    count = (hi-first)//WHEEL+1
    prime_flags = wheel_prime_flags(first,count,0,primes_through(isqrt(hi+8)))
    rough_modulus = prod(primes_through(107))
    true_all = set(physical_stock(x))
    mothers, genuine = [], []
    for tag in labels:
        i0 = -(first+2)*pow(WHEEL,-1,tag) % tag
        for i in range(i0,count,tag):
            if not prime_flags[i]:
                continue
            q = first+WHEEL*i
            v = (q+2)//tag
            if gcd((q+6)*((q+8)//5)*v,rough_modulus) != 1:
                continue
            mothers.append(q)
            if q in true_all:
                genuine.append(q)
    assert len(set(mothers)) == len(mothers) and set(genuine) <= set(mothers)
    assert set(genuine) == {q for q in true_all if any((q+2)%s==0 for s in labels)}
    h_parent, h_right = hit_tables(mothers,base), hit_tables(genuine,base)
    worst, worst_row = None, None
    for bs in product(*(range(p) for p in base)):
        a, b = (1 << len(mothers))-1, (1 << len(genuine))-1
        for p, residue in zip(base,bs):
            a &= ~h_parent[p][residue]
            b &= ~h_right[p][residue]
        ma, mb = a.bit_count(), b.bit_count()
        ratio = Fraction(mb,ma)
        if worst is None or ratio < worst:
            worst, worst_row = ratio, (bs, mb, ma)
    bs, mb, ma = worst_row
    independent = lambda qs: sum(all((r-q)%p and (r+2-q)%p for p,r in zip(base,bs)) for q in qs)
    assert (independent(genuine),independent(mothers)) == (mb,ma)
    return len(mothers), len(genuine), worst, worst_row


def complementary_label(rights, tag=23):
    rough = prod(primes_through(107))
    first = [(q,) for q in rights if (q+2) % tag == 0]
    second = [(q,) for q in rights if q % tag == 1 and gcd(q+2,rough) == 1]
    ca, cb = crt_projection(first,0), crt_projection(second,0)
    # Either family can be blocked on its own. No digit at tag blocks both.
    block_a, block_b = {-2 % tag,-4 % tag}, {1 % tag,-1 % tag}
    assert block_a.isdisjoint(block_b)
    exact = min(min(ca),min(cb))
    return len(first),len(second),min(ca),min(cb),len(ca)*tag,exact


if __name__ == "__main__":
    stocks, mass, bounds = run()
    print("Actual tag stocks; minimum normalized aggregate on the coarse wheel:",stocks, mass)
    for t, (card, ratio) in bounds.items():
        print("threshold, minimum number of usable labels, uncertified fraction:",t,card,ratio,float(ratio))
    print("Actual primes with three rough forms, genuine tagged rights, minimum share and row:",compare_prime_mother())
    print("Two complementary classes at 23, exact worst compatible count:",complementary_label(physical_stock(10**11)))
