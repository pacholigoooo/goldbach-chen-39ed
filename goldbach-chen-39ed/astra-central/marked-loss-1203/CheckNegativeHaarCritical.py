"""Rational enclosures of negative-parameter Haar means on the two original targets."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import factorial, isqrt, lcm

from CheckSplitHaarDifference import (
    conditioned_weight, haar_interval, outward, permutations, physical_fibre, primes_up_to,
    residual_pairs,
)


def partition_blocks(s):
    if s == 3:
        return [(1, 2, 4)]
    if s == 4:
        return [(1, 2, 12)]
    if s == 5:
        return [(1 << a,
                 (1 << ((a+1) % 5)) | (1 << ((a-1) % 5)),
                 (1 << ((a+2) % 5)) | (1 << ((a-2) % 5))) for a in range(5)]
    if s == 6:
        blocks = []
        for a, e in enumerate((1, 4, 3, 0, 5, 2)):
            x, y = 1 << a, (1 << e) | (1 << ((e+1) % 6))
            blocks.append((x, y, 63 ^ x ^ y))
        for a in range(3):
            x = (1 << a) | (1 << (a+3))
            blocks.append((x, 21 & ~x, 42 & ~x))
        return blocks
    blocks = []
    u, v = 1 << (s-2), 1 << (s-1)
    for a, b, c in partition_blocks(s-2):
        blocks.extend(((a | u, b | v, c), (a, b | u, c | v), (a | v, b, c | u)))
    return blocks


def angle_bounds():
    cosine_exponents = []
    # Machin's identity and the alternating arctangent series.
    arctan_lower = sum(F((-1)**i, (2*i+1)*5**(2*i+1)) for i in range(4))
    assert 16*arctan_lower-F(4,239) > F(333,106)
    for s in range(3, 13):
        groups = partition_blocks(s)
        full = (1 << s)-1
        cuts = []
        for a,b,c in groups:
            assert a and b and c and not (a&b or b&c or c&a) and a|b|c == full
            cuts.extend(min(z, full ^ z) for z in (a,b,c))
        assert len(set(cuts)) == len(cuts)
        x = F(333, 106*s)
        upper = sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(5))
        cos_power = {3:F(1,8), 4:F(1,4), 6:F(27,64)}.get(s, upper**s)
        exponent = (2**s*(1-cos_power)-4)/4
        assert exponent > 0
        cosine_exponents.append(exponent)
        print('axis rank, disjoint triples, floor of cosine exponent', s, len(groups), int(exponent))
    for s, floor in ((10,100),(11,186),(12,347)):
        assert cosine_exponents[s-3] > floor
    assert 9**2*25**3 > (6*17)**3
    assert 5*F(7,8)**2/(1+F(1,64)) == F(49,13)
    assert 5*F(31,32)**2/(1+F(1,1024)) == F(961,205)
    assert F(13,189)*F(49,13) == F(7,27)
    assert 5*F(13,189) == (F(7,27)+F(3,7))/2
    assert F(7,512*216**2) < F(294,10**9)
    ratio = (F(49,81)+F(2,625))/(512*(1-F(4,625)))
    assert ratio == F(30787,25754112) < F(1,836)


@dataclass
class Coefficients:
    values: list
    denominator: int
    error: F

    def norm(self):
        return F(sum(abs(v) for v in self.values), self.denominator)


def kernel(length, moves, scales, cutoff):
    values = [1]+[0]*(length-1)
    denominator = 1
    total, kept = F(1), F(1)
    for scale in scales:
        t = abs(scale)
        for forward, backward in moves:
            up, down = values, values
            for j in range(1, cutoff+1):
                up = [up[i] for i in forward]
                down = [down[i] for i in backward]
                if scale < 0 and j % 2:
                    values = [t*v-a-b for v,a,b in zip(values, up, down)]
                else:
                    values = [t*v+a+b for v,a,b in zip(values, up, down)]
            denominator *= t**cutoff*(t*t-1)
            total /= (t-1)**2
            kept *= 1-F(2, (t+1)*t**cutoff)
    return Coefficients(values, denominator, total*(1-kept))


def axis_data(length, moves):
    b,c,joint = [kernel(length, moves, ts, 28) for ts in ((-2,), (4,), (-2,4))]
    den = lcm(b.denominator, c.denominator, joint.denominator)
    scales = [-den//b.denominator, -2*den//c.denominator, 27*den//joint.denominator]
    vals = [scales[0]*v+scales[1]*w+scales[2]*z for v,w,z in zip(b.values,c.values,joint.values)]
    axis = Coefficients(vals, 24*den, (b.error+2*c.error+27*joint.error)/24)
    return b,c,joint,axis


def joint_average(a,b):
    # All the finite coefficient arrays are invariant under inversion of the group class.
    val = F(sum(x*y for x,y in zip(a.values,b.values)), a.denominator*b.denominator)
    err = a.error*b.norm()+b.error*a.norm()+a.error*b.error
    return val-err, val+err


def linear(terms):
    lo,hi = F(0),F(0)
    for weight,(a,b) in terms:
        lo += min(weight*a,weight*b)
        hi += max(weight*a,weight*b)
    return lo,hi


def finite_fibres():
    x = 10**7
    small = primes_up_to(isqrt(2*x+8))
    for n,wheel,arm in ((16500766,647,'A'), (16500760,653,'B')):
        totals = {}
        both = high_high = 0
        filtered_cost = F(0)
        for q, qf, tf in physical_fibre(x,n,wheel,arm,small):
            left, right = residual_pairs(q,qf,0), residual_pairs(q,tf,2)
            length,moves = permutations(q,left+right)
            q_data, t_data = axis_data(length,moves[:len(left)]), axis_data(length,moves[len(left):])
            minus,four,mixed,score = [joint_average(a,b) for a,b in zip(q_data,t_data)]
            plus = haar_interval(2,length,moves,28)
            count = int(len(qf) == len(tf) == 1)
            both += count
            high_high += int(min(len(qf),len(tf)) >= 3)
            multiplier = conditioned_weight(len(qf)+len(tf)-2)
            if min(len(qf),len(tf)) >= 3:
                filtered_cost += multiplier/216**2
                if q == 8671547:
                    assert score[0] > 0 and not count
                    print('actual double composite positive product', n, q, 'outward 10^-12', *outward(score,12))
            if len(moves) == 1:
                z = F(-1,2)**length
                exact = (1+z)/(3*(1-z))
                assert minus[0] <= exact <= minus[1]
            blocks = sum(len(partition_blocks(s)) for s in (len(qf),len(tf)) if s >= 3)
            assert minus[0] <= F(49,81)**blocks*plus[1]
            two = linear([(F(49,36),four),(-F(13,36),minus)])
            three = linear([(F(5,4),four),(-F(1,8),plus),(-F(1,8),minus)])
            joint = linear([(F(27,24),mixed),(-F(2,24),four),(-F(1,24),minus)])
            assert all(interval[0] <= count for interval in (two,three,joint))
            if len(moves) == 1:
                assert joint[0] <= 0 <= joint[1]
            if len(qf) == 2 or len(tf) == 2:
                assert score[0] <= 0 <= score[1]
                score = (F(0),F(0))
            for key, interval in [('S(-2)',minus), ('sharp two',two), ('sharp three',three),
                                  ('joint -2,4',joint), ('two axis scores',score),
                                  ('filtered joint',linear([(multiplier,joint)])),
                                  ('filtered cross',linear([(multiplier,score)]))]:
                old = totals.get(key,(F(0),F(0)))
                totals[key] = (old[0]+interval[0], old[1]+interval[1])
        assert both == (0 if arm == 'A' else 2)
        score = totals['two axis scores']
        totals['two axis lower'] = (score[0]-F(high_high,216**2),score[1]-F(high_high,216**2))
        filtered = totals['filtered cross']
        totals['filtered lower'] = (filtered[0]-filtered_cost,filtered[1]-filtered_cost)
        assert totals['two axis lower'][0] <= both
        if arm == 'B':
            assert totals['filtered cross'] == (2,2)
        print('target, genuine, both high',n,both,high_high)
        for k,bounds in totals.items():
            print(k,'outward units of 10^-6',*outward(bounds))


if __name__ == '__main__':
    angle_bounds()
    finite_fibres()
