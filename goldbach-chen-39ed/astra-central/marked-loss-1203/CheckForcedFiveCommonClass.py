"""Exact physical factorizations and norm counts for the forced class above 5."""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from CheckPhysicalJointLambda2 import factors, positive_log_bounds, primes_up_to


def norm_count(w, m, power):
    """Count ideals in C^power by generators of I times conjugate(P)^power, modulo ±1."""
    discr_abs = 4*w-1
    norm4 = 4*5**power*m
    bound = isqrt(norm4//discr_abs)
    # Here m is nonsquare and prime to 5. Thus a generator cannot have y=0.
    assert isqrt(norm4)**2 != norm4
    count = 0
    for y in range(1, bound+1):
        square = norm4-discr_abs*y*y
        x = isqrt(square)
        if x*x != square or (x-y) % 2:
            continue
        for signed_x in ((x, -x) if x else (0,)):
            if power and ((signed_x+3*y) % 5 or not (signed_x-3*y) % 5):
                continue
            count += 1
    return count


def reduced_form(a, middle, c):
    """Reduce a positive definite primitive form by determinant-one substitutions."""
    while True:
        shift = (a-middle)//(2*a)
        c += middle*shift+a*shift*shift
        middle += 2*a*shift
        if a <= c:
            return a, (abs(middle) if a == c else middle), c
        a, middle, c = c, -middle, a


def from_root(w, norm, root):
    """The oriented norm form of the ideal (norm, theta-root)."""
    c, remainder = divmod(root*root-root+w, norm)
    assert not remainder
    return reduced_form(norm, 1-2*root, c)


def multiply_by_five(w, form):
    """Multiply the class by the prime (5, theta+1) using coprime ideal norms."""
    a, middle, c = form
    shift = next(i for i in range(3) if (a+middle*i+c*i*i) % 5)
    norm, middle = a+middle*shift+c*shift*shift, middle+2*c*shift
    root = (1-middle)//2
    lift = ((-1-root)*pow(norm, -1, 5)) % 5
    return from_root(w, 5*norm, root+norm*lift)


def oriented_forms(w, groups):
    roots, norm = [0], 1
    for primes, root_pair in groups:
        for prime in primes:
            inverse = pow(norm, -1, prime)
            roots = [root+norm*(((local-root)*inverse) % prime)
                     for root in roots for local in root_pair]
            norm *= prime
    return [from_root(w, norm, root) for root in roots]


def five_cycle(w, forms):
    """Traverse the entire cyclic subgroup with constant storage outside requested hits."""
    principal = (1, 1, w)
    form, power = principal, 0
    wanted, hits = set(forms), {}
    while True:
        if form in wanted:
            assert form not in hits
            hits[form] = power
        form = multiply_by_five(w, form)
        power += 1
        if form == principal:
            return power, [hits.get(item) for item in forms]


def lifted_five_classes(w, period):
    """Construct each P^j directly by Hensel lifting a root modulo 5^j."""
    principal = (1, 1, w)
    powers = {principal: 0}
    modulus, root = 5, 4
    for power in range(1, period+1):
        form = from_root(w, modulus, root)
        if power == period:
            assert form == principal
            break
        assert form not in powers
        powers[form] = power
        value, remainder = divmod(root*root-root+w, modulus)
        assert remainder == 0
        digit = (-value*pow(2*root-1, -1, 5)) % 5
        root += digit*modulus
        modulus *= 5
    return powers


def direct_checks():
    trial = primes_up_to(70_000)
    points = (
        (1_160_066_812, 1_740_100_840, 981_928_853, 'B',
         [[981928853], [981928859], [1621,121151], [6221,157841], [758171987], [61,12429049]],
         (17,17), (29895,1139,3253,5345), (1528,[1527,927,601,1],[0,0])),
        (1_160_066_812, 1_740_100_840, 1_015_058_453, 'B',
         [[1015058453], [1015058459], [203011691], [15031,67531], [725042387], [6257,115877]],
         (17,17), (18249,3167,3797,5425), (7458,[7457,1],[0,0])),
        (1_160_066_812, 1_740_100_840, 1_014_915_653, 'B',
         [[1014915653], [1014915659], [13,15614087], [37,27430153], [725185187], [725185189]],
         (1,17), (9647,15181,3253,5435), (260,[259,None,None,1],[0,0])),
        (1_160_066_812, 1_740_101_800, 974_102_453, 'B',
         [[974102453], [11,193,463,991], [194820491], [5779,168559], [765999347], [2777,275837]],
         (1,257), (13993,13949,11197,1285), (352,[351,1],[0]+[None]*14+[0])),
        (1_160_066_812, 1_740_101_800, 977_932_853, 'B',
         [[977932853], [977932859], [195586571], [41,23852021], [762168947], [137,5563277]],
         (1,257), (3977,15509,18595,1109), (5462,[5461,1],[0,0])),
        (100_000_000, 150_000_214, 87_075_797, 'A',
         [[87075797], [19,179,25603], [17415161], [59,1475861], [62924417], [62924419]],
         (1,1), (7399,2843,2859,6281), (1660,[1659,1],[0,911,1207,458,1202,453,749,0])),
    )
    for scale, n, q, branch, expected, norm_menu, coordinates, expected_cycle in points:
        gamma0, gamma = (8,2) if branch == 'A' else (2,8)
        u, t, v, p = (q+gamma0)//5, q+6, q+gamma, n-q
        w = 5*u-2
        assert scale+scale//2 < n <= 2*scale and n % 6 == 4
        if branch == 'A':
            assert n % 30 in (4,16,28) and q % 4200 == (3797 if n % 7 in (2,4) else 1397)
        else:
            assert n % 30 in (10,22) and q % 4200 == (653 if n % 7 in (1,3) else 2453)
        assert all(5*scale//6 < m <= 7*scale//8 for m in (q,t,5*u-8,w))
        actual = [factors(m, trial) for m in (q,t,u,v,p,p+2)]
        assert actual == expected
        prime_factors = [5] + sum(actual, [])
        assert len(set(prime_factors)) == len(prime_factors)
        xx, yy, zz, ss = coordinates
        h_q, h_t = norm_menu
        assert q == xx*xx+4*h_q*yy*yy and t == zz*zz+2*h_t*ss*ss
        assert all(vv > 0 and vv % 2 for vv in coordinates)
        if h_t == 17:
            for m, coeff in ((q, 4), (t, 2)):
                assert any(isqrt(m-coeff*k*k)**2 == m-coeff*k*k
                           for k in range(1, isqrt(m//coeff)+1, 2))
            assert q % 17 == 13 and (4*w-1) % 17 == 0 and (4*w-1) % 289 != 0
            assert len(actual[1]) == 1 and [pow(vv,8,17) for vv in (5,u,t)] == [16,16,1]
            ds = factors(4*w-1, trial)
            assert any(l > 23 and l % 5 in (2,3) and ds.count(l) == 1 for l in ds)
        for j in range(7):
            assert norm_count(w, u, j) == int(j == 1)
            assert norm_count(w, t, j) == 2*int(j == 0)
        for j in range(6):
            # Enumerate every possible imaginary coordinate, including the large ones.
            assert norm_count(w, u*t, j) == 2*int(j == 1)
        b = 1 if branch == 'A' else 5
        u_group, t_group = (actual[2], (-1,2)), (actual[1], ((1-b)//2,(1+b)//2))
        u_forms = oriented_forms(w, (u_group,))
        t_forms = oriented_forms(w, (t_group,))
        mixed = oriented_forms(w, (u_group, t_group))
        period, locations = five_cycle(w, u_forms+t_forms+mixed)
        start_t, start_mixed = len(u_forms), len(u_forms)+len(t_forms)
        assert (period, locations[:start_t], locations[start_t:start_mixed]) == expected_cycle
        # Each tabulated point has one genuinely prime axis, whose ideals are in the subgroup.
        _, u_powers, t_powers = expected_cycle
        predicted = Counter((i+j) % period for i in u_powers for j in t_powers
                            if i is not None and j is not None)
        assert Counter(j for j in locations[start_mixed:] if j is not None) == predicted
        if q in (1_014_915_653, 974_102_453):
            extra = u_forms[1:-1] if q == 1_014_915_653 else t_forms[1:-1]
            assert sum(count**2 for count in Counter(extra).values()) == (2 if q == 1_014_915_653 else 14)
            assert predicted == {1:2, period-1:2}
            independent = lifted_five_classes(w, period)
            assert [independent.get(f) for f in u_forms+t_forms+mixed] == locations
        print('class of 5: order, U powers, t powers', *expected_cycle)
        print(branch, n, q, 'Omega(U),Omega(t),Omega(V)', *(len(actual[i]) for i in (2,1,3)))


def check_congruence():
    trial = primes_up_to(100)
    for m in (1, 5):
        for d in (1, 7, 11):
            a = m*d
            for r in range(1, a, 2):
                if gcd(a, r) != 1:
                    continue
                modulus = a*a-r*r
                odd_primes = set(factors(modulus, trial)) - {2}
                for b in (1, 5):
                    for sign in (-1, 1):
                        constant = (9+b*b)*a*a-6*sign*b*a*r
                        square = (3*a-sign*b*r)**2
                        assert (constant-square) % modulus == 0
                        roots = sum((4*d*d*y*y-constant) % modulus == 0
                                    for y in range(modulus))
                        assert roots <= 64*2**len(odd_primes)
                        for prime in odd_primes:
                            assert square % prime != 0 and d % prime != 0


def constant_checks():
    _, log2_upper = positive_log_bounds(Fraction(2))
    _, log_three_halves_upper = positive_log_bounds(Fraction(3,2))
    log_seven_sixths_lower, _ = positive_log_bounds(Fraction(7,6))
    low_omega_gain = Fraction(1,3) - Fraction(2,3)*log_three_halves_upper
    assert (1-log2_upper)/4 > Fraction(767,10_000)
    assert low_omega_gain > Fraction(630,10_000)
    assert low_omega_gain - Fraction(1,20) > Fraction(1,100)
    assert log_seven_sixths_lower/6 > Fraction(256,10_000)
    assert 2*Fraction(2,5) + Fraction(1,4)/2 == Fraction(37,40)
    for u0, gamma0, q0 in ((281,8,1397), (761,8,3797), (491,2,2453), (131,2,653)):
        assert 5*u0-gamma0 == q0
    assert 1_015_058_453 % (4200*17) == 981_928_853 % (4200*17)


if __name__ == '__main__':
    constant_checks()
    check_congruence()
    direct_checks()
    print('four progressions, outward constants, modular roots and full directed mixed counts verified')
