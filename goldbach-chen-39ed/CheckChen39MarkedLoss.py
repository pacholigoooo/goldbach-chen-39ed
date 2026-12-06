"""Exact signed lower bounds on the two preselected original 39ed test blocks."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import comb, factorial

from CheckChen39AxisPrimeMass import X, candidate_rows
from CheckChen39HalfDivisorKernel import factors, literal_witnesses


LEVEL = 8317
STARTS = (150_000_004, 160_000_000)
CUTS = (17, 31, 61, 113, 443)
SMALL_PRIMES = (11, 13, 17)


@cache
def profile(u, w):
    tags = []
    fees = 0
    for m in (u, w):
        primes = factors(m)
        assert len(primes) == len(set(primes))
        small = [r for r in primes if r**3 <= m]
        if not small:
            assert len(primes) <= 2
            # Explicit balanced product r*s=m with r<=s and r**3>m.
            # This is a separate arithmetic charge, not an ordinary CRT sum.
            fees += int(len(primes) == 2)
        tags.extend(small)
    assert len(tags) == len(set(tags))
    return tuple(tags), fees


@dataclass
class Moments:
    base: int = 0
    first: int = 0
    second: int = 0

    def add(self, base, count):
        self.base += base
        self.first -= base * count
        self.second -= base * count**2

    def merge(self, other):
        self.base += other.base
        self.first += other.first
        self.second += other.second

    def coefficient(self):
        assert 0 <= self.first <= self.second
        return Fraction(self.first, self.second) if self.second else Fraction(0)

    def evaluate(self, a):
        return self.base + 2*a*self.first - a*a*self.second

    def optimum(self):
        a = self.coefficient()
        value = self.evaluate(a)
        if self.second:
            assert value == self.base + Fraction(self.first**2, self.second)
        return value


def ceiling_nonnegative(value):
    value = Fraction(value)
    return max(0, -(-value.numerator // value.denominator))


def exp_upper(x, last):
    first_omitted = x**(last+1)/factorial(last+1)
    ratio = x/(last+2)
    assert 0 < ratio < 1
    return sum(x**k/factorial(k) for k in range(last+1)) + first_omitted/(1-ratio)


def check_arithmetic():
    x = Fraction(4)
    assert sum(x**k/factorial(k) for k in range(17)) > 50
    assert exp_upper(x, 16) < 55
    assert exp_upper(2*x, 40) < 2981
    t = 256
    assert 8*(110*t*t)**6 * 8**t * 10**233 < factorial(t)
    assert (110*t*t)**6 * 8**t * 10**238 < 6300*factorial(t)
    assert Fraction(t-1, t*t) < Fraction(1,250)
    assert Fraction(1,t) + Fraction(2064,50*t*t) < Fraction(1,200)
    base = Fraction(26604523563, 10**12)
    loss = Fraction(8,5)*8**32/factorial(32)
    assert base/2981-loss > Fraction(844, 10**8)
    radius, primary, max_y = Fraction('.24999'), Fraction('.092'), Fraction('.0001')
    low = 5*max_y/2
    single = radius/(radius-primary-Fraction('.075')-max_y-low)
    double = radius/(radius-primary-2*Fraction('.05')-low)
    assert single < Fraction('3.1') and double < Fraction('4.4')
    assert 2*Fraction('3.1')/(Fraction('.026')*Fraction('.075')) < 3200
    assert Fraction('4.4')/(Fraction('.026')*Fraction('.05')**2) < 68000
    assert 1-Fraction(3200,65536) > Fraction('.951')
    assert 1-Fraction(68000,65536**2) > Fraction('.999984')
    inner, euler, low_loss = Fraction('.249'), Fraction('1.782'), Fraction('.0001')
    assert Fraction(5,10**8)/(radius-inner) < low_loss
    p_single = (inner-primary-max_y)/(euler*radius)-low_loss
    p_double = (inner-primary)**2/(2*(euler*radius)**2)-low_loss
    assert 0 < 1/(radius*p_single) < Fraction('11.37')
    assert 0 < 1/(radius**2*p_double) < 259
    assert 2*Fraction('11.37')/Fraction('.058') < 400
    assert 259/Fraction('.058') < 4500
    assert 1-Fraction(400,65536) > Fraction('.9938')
    assert 1-Fraction(4500,65536**2) > Fraction('.9999989')
    # Both empty counts and the first omitted layer are included.
    for n in range(64):
        for k in range(12):
            degree = 2*k+1
            signed = sum((-1)**i * comb(n, i) for i in range(degree+1))
            assert 0 <= int(n == 0)-signed <= comb(n, degree+1)


def collect(start):
    targets = range(start, start+6000, 6)
    truths = literal_witnesses(X, targets)
    moments_by_n = {}
    totals = Counter()
    for n, rows in candidate_rows(True, targets):
        local = {cut: Moments() for cut in CUTS}
        base_total = 0
        met = Counter()
        true_total = 0
        invisible_loss = 0
        three_layers = blank = false_blank = truncation = 0
        left_fee = right_fee = refund = 0
        for q, u, w in rows:
            tags, fee = profile(u, w)
            base = 1-len(tags)-fee
            true = int((n, q) in truths)
            assert true == int(not tags and fee == 0)
            assert base <= true
            if tags:
                assert base <= 0
            else:
                assert base == true - int(fee == 2)
                invisible_loss += int(fee == 2)
            base_total += base
            true_total += true
            small_count = sum(r <= 23 for r in tags)
            assert all(r not in (2, 3, 5, 7) for r in tags)
            assert small_count <= 5
            score = 1-small_count+comb(small_count,2)-comb(small_count,3)
            gap = int(small_count == 0)-score
            assert gap == (comb(small_count-1,3) if small_count else 0)
            three_layers += score
            blank += int(small_count == 0)
            false_blank += int(small_count == 0 and not true)
            if small_count == 0:
                left = len(factors(u)) > 1
                right = len(factors(w)) > 1
                left_fee += left
                right_fee += right
                refund += left and right
            truncation += gap
            for prime in SMALL_PRIMES:
                if prime in tags:
                    met[prime] -= base
            for cut, record in local.items():
                count = sum(r <= cut for r in tags)
                record.add(base, count)
        assert all(record.base == base_total for record in local.values())
        best_mask = max(0, base_total, *(base_total+met[p] for p in SMALL_PRIMES))
        assert best_mask <= true_total
        assert three_layers+truncation == blank == true_total+false_blank
        assert false_blank == left_fee+right_fee-refund
        moments_by_n[n] = (local, true_total)
        totals.update(rows=len(rows), truth=true_total, truth_targets=int(true_total>0),
                      baseline=ceiling_nonnegative(base_total), baseline_targets=int(base_total>0),
                      strict_single=best_mask, strict_single_targets=int(best_mask>0),
                      signed_base=base_total, zero_loss=invisible_loss,
                      exact_screen=ceiling_nonnegative(true_total-invisible_loss),
                      exact_screen_targets=int(true_total>invisible_loss),
                      small_blank=blank, small_false=false_blank, three_layers=three_layers,
                      three_positive=int(three_layers>0), three_loss=truncation,
                      left_fee=left_fee, right_fee=right_fee, two_axis_refund=refund,
                      before_refund=three_layers-left_fee-right_fee,
                      before_refund_positive=int(three_layers>left_fee+right_fee),
                      fee_corrected=ceiling_nonnegative(three_layers-false_blank),
                      fee_corrected_targets=int(three_layers>false_blank))
    assert totals["truth"] == len(truths)
    return moments_by_n, totals


def describe(block, data, training_coefficients):
    rows, totals = data
    for cut in CUTS:
        pooled = Moments()
        optimal = fixed = n_optimal = n_fixed = 0
        for records, truth in rows.values():
            moment = records[cut]
            pooled.merge(moment)
            best = ceiling_nonnegative(moment.optimum())
            frozen = ceiling_nonnegative(moment.evaluate(training_coefficients[cut]))
            assert 0 <= frozen <= best <= truth
            optimal += best
            fixed += frozen
            n_optimal += best > 0
            n_fixed += frozen > 0
        assert pooled.optimum() <= totals['truth']
        # Print the rational coefficient so fitting can be reproduced without rounding.
        print("cut", cut, "fit", str(pooled.coefficient()),
              "base", pooled.base, "first", pooled.first, "second", pooled.second,
              "per-target", (n_optimal, optimal), "frozen", (n_fixed, fixed),
              "frozen-sign", str(pooled.evaluate(training_coefficients[cut])), flush=True)
    print("block", block, dict(totals), flush=True)


def run():
    check_arithmetic()
    upper = 7*X//8
    assert 443**3 <= upper < 444**3
    assert max(SMALL_PRIMES)*443 <= LEVEL
    assert 17*19*23 == 7429 <= LEVEL
    assert LEVEL**100 <= X**49 < (LEVEL+1)**100
    training = collect(STARTS[0])
    coefficients = {}
    for cut in CUTS:
        pooled = Moments()
        for local, _ in training[0].values():
            pooled.merge(local[cut])
        coefficients[cut] = pooled.coefficient()
    describe(STARTS[0], training, coefficients)
    holdout = collect(STARTS[1])
    describe(STARTS[1], holdout, coefficients)
    assert [training[1]["rows"], holdout[1]["rows"]] == [93535, 92642]
    assert [training[1]["truth"], holdout[1]["truth"]] == [5562, 5486]


if __name__ == "__main__":
    run()
