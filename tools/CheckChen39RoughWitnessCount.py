"""Check the full six tests for 39ed and their square/cube boundary cases."""

from math import lcm

from Chen39HigherPrimeCoverSearch import smallest_factors_and_omega


def masks(limit, cut, least, omega):
    prime = bytearray(limit + 1)
    two = bytearray(limit + 1)
    rough_prime = bytearray(limit + 1)
    rough_two = bytearray(limit + 1)
    high_false = low_false = equal_square = equal_cube = 0
    for m in range(2, limit + 1):
        a = least[m]
        prime[m] = a == m
        two[m] = omega[m] <= 2
        rough_prime[m] = m < (cut*a)**2
        rough_two[m] = m < (cut*a)**3 or rough_prime[m//a]
        assert prime[m] <= rough_prime[m] and two[m] <= rough_two[m]
        if m >= cut**6 and rough_prime[m] and not prime[m]:
            assert omega[m] == 2 and least[m//a] == m//a
        if m >= cut**12 and rough_two[m] and not two[m]:
            b = least[m//a]
            c = m//(a*b)
            assert a <= b <= c and least[c] == c and omega[m] == 3
            if m < (cut*a)**3:
                high_false += 1
            else:
                assert a*b*b <= m < cut*cut*a*b*b
                low_false += 1
        if m == (cut*a)**2:
            assert not rough_prime[m]
            equal_square += 1
        if m == (cut*a)**3:
            assert rough_two[m] == rough_prime[m//a]
            equal_cube += 1
    return prime, two, rough_prime, rough_two, (high_false, low_false, equal_square, equal_cube)


def counts(prime, two, limit):
    left = bytearray(prime[m] and two[m+2] for m in range(limit+1))
    right = bytearray(left[q] and prime[q+6] and two[q+8] for q in range(limit+1))
    # Coefficients are <=limit+1; each convolution entry has its own byte block.
    width = ((limit+1).bit_length()+7)//8
    def pack(mask):
        blocks = bytearray(len(mask)*width)
        blocks[::width] = mask
        return int.from_bytes(blocks, 'little')
    values = (pack(left)*pack(right)).to_bytes((2*limit+1)*width, 'little')
    return [int.from_bytes(values[n*width:(n+1)*width], 'little') for n in range(limit+1)]


def check_scales():
    scales = (256, 4096, 32768)
    top = 2*max(scales)+8
    least, omega = smallest_factors_and_omega(top)
    prime, two, rprime, rtwo, edge = masks(top, 2, least, omega)
    assert min(edge) > 0
    result = []
    for x in scales:
        exact, upper = [counts(a, b, 2*x) for a, b in ((prime,two),(rprime,rtwo))]
        targets = [n for n in range(x+x//2+1, 2*x+1) if n % 6 == 4]
        assert all(exact[n] <= upper[n] for n in targets)
        if x == scales[0]:
            for n in targets:
                for primes, companions, table in ((prime,two,exact),(rprime,rtwo,upper)):
                    brute = sum(1 for p in range(n+1) if primes[p] and companions[p+2]
                                and primes[n-p] and companions[n-p+2]
                                and primes[n-p+6] and companions[n-p+8])
                    assert brute == table[n]
        result.append((x,len(targets),sum(exact[n] for n in targets),
                       sum(upper[n]-exact[n] for n in targets)))
    return edge,result


def check_routing():
    cases = 0
    for modulus in (11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        for n in range(modulus):
            for use_a in (True,False):
                if use_a:
                    x = -10 if n in ((-12)%modulus,(-14)%modulus) else -4
                else:
                    x = 14 if n in (4,6) else 8
                a_forms = (x,x-2,x-8,x-6,n+8-x,n+10-x)
                b_forms = (x,x-2,x+4,x+6,n+2-x,n+4-x)
                use, other = (a_forms,b_forms) if use_a else (b_forms,a_forms)
                assert all(z % modulus for z in use)
                # The other third prime or one of its two left tests is killed.
                assert any(other[j] % modulus == 0 for j in (2,4,5))
                cases += 1
    return cases


def check_weighted_counts():
    x, cut, z = 256, 2, 11
    p_shared, q_shared = 11801, 33581
    least, omega = smallest_factors_and_omega(q_shared+8)
    prime, two, rprime, rtwo, _ = masks(q_shared+8, cut, least, omega)
    denominator = lcm(*(s for s in range(2,z+1) if least[s] == s))

    def weight(m):
        return denominator//least[m] if least[m] <= z else denominator

    good_total = extra_total = 0
    for n in range(x+x//2+1, 2*x+1):
        if n % 6 != 4:
            continue
        upper = good = extra = 0
        for p in range(n+1):
            q = n-p
            passes = rprime[p] and rtwo[p+2] and rprime[q] and rtwo[q+2] and rprime[q+6] and rtwo[q+8]
            real = prime[p] and two[p+2] and prime[q] and two[q+2] and prime[q+6] and two[q+8]
            w = weight(p+2)*weight(q+2)*weight(q+8)
            assert 0 < w <= denominator**3
            upper += passes*w
            good += real*w
            extra += (passes and not real)*w
        assert good+extra == upper
        good_total += good
        extra_total += extra
    assert least[p_shared+2] == least[q_shared+2] == 11
    assert rtwo[p_shared+2] and rtwo[q_shared+2] and not two[p_shared+2] and not two[q_shared+2]
    assert all(prime[s] for s in (p_shared, q_shared, q_shared+6, q_shared+8))
    assert weight(p_shared+2)*weight(q_shared+2)*weight(q_shared+8)*11**2 == denominator**3
    return good_total, extra_total, denominator**3


def check_local_factors():
    least, _ = smallest_factors_and_omega(251)
    checked = 0
    for ell in range(11,252):
        if least[ell] != ell:
            continue
        collisions = {(-2*j) % ell: c for j,c in enumerate((1,2,1,1,2,1))}
        for n in range(ell):
            roots = {t % ell for t in (0,-2,-6,-8,n,n+2)}
            assert 6-len(roots) == collisions.get(n,0)
            checked += 1
    return checked


def check_long_right_examples():
    x, y = 4096, 100
    least, omega = smallest_factors_and_omega(2*x+8)

    def chen(m):
        return m >= 2 and least[m] == m and omega[m+2] <= 2

    right = [q for q in range(2,2*x+1) if chen(q) and chen(q+6)]
    short = [q for q in right if q <= y]
    assert 7 in short
    assert all(not chen(n-7) for n in range(x+x//2+1,2*x+1) if n % 6 == 4)
    rows = ((4,6424,4283), (10,6430,4391), (16,6256,4127),
            (22,6232,4133), (28,6388,4391))
    for b,n,q in rows:
        assert x+x//2 < n <= 2*x and n % 30 == b
        assert x < q < n and q in right and chen(n-q)
        assert (n-q) % 30 in (11,17,29)
        assert not any(chen(n-a) for a in short)
    for q in range(5,2*x+1):
        block = x-(q+1)//2
        assert block+block//2+1+q >= x+x//2+1 and 2*block+q <= 2*x
    return rows


if __name__ == '__main__':
    edge, rows = check_scales()
    print('false triples in upper and cofactor branches; boundary equalities:', edge)
    print('X, target count, genuine representations, excess representations:')
    for row in rows:
        print(*row)
    print('both fixed-class routes on prime residue fields:', check_routing())
    print('weighted true and excess numerators, common denominator:', check_weighted_counts())
    print('prime and target residue pairs, six local roots:', check_local_factors())
    print('five rows, actual targets and right endpoints above X with no short alternative:',
          check_long_right_examples())
