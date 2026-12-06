"""Outward bounds and the finite shared-core experiment. Python standard library."""

from fractions import Fraction as Q
from math import gcd, isqrt

from CheckFees import SCALE, ceil_scaled, floor_scaled, log_bounds, show, triple_integral


A, B, D = Q(".15"), Q(".336"), Q(".49949")
K0, K1 = Q(".345"), Q(".3476")
H0, H1 = Q(".210"), Q(".211")
S0, S1 = Q(".375"), Q(".376")
OLD_HIGH, THIRD = Q(".328"), Q(1, 3)
CHI, DENSITY = Q("1.43"), Q(".98")


def certificate():
    assert 2 < D/A < 4 and 1 < (D-K1)/A <= (D-A)/A < 3
    assert 1-2*B == OLD_HIGH and 3*B > 1
    assert A < H0 < H1 < OLD_HIGH and K1 < S0 < S1 < (1-H1)/2
    assert 1-H1-S1 > K1
    core = triple_integral(A, OLD_HIGH)
    base_log = log_bounds((D-A)*(D-B)/(A*B))
    tag_log = log_bounds(K1*(D-K0)/(K0*(D-K1)))
    base = tuple(A*v/(2*D) for v in base_log)
    tag = tuple(A*v/(2*D) for v in tag_log)
    rectangle = (H1-H0)*(S1-S0)/(H0*S0*(1-H1-S1))
    balance = base[0]-tag[1]-A*(384*rectangle+CHI*core[1])/(4*DENSITY)
    assert balance > Q(".00020610")
    assert 384*rectangle < Q(".011807")
    assert 96*A*rectangle/DENSITY < Q(".00045179")

    def cross_section_lower(k):
        upper_h = min(OLD_HIGH, 1-2*k)
        ratio = upper_h*(1-k-A)/(A*(1-k-upper_h))
        return log_bounds(ratio)[0]/(k*(1-k))

    def middle_mass_lower(left, right):
        step = (right-left)/32
        return step*sum(cross_section_lower(left+j*step) for j in range(1, 33))

    near = middle_mass_lower(THIRD, B)
    interior = middle_mass_lower(K0, K1)
    # In (k,l) coordinates k lies between B and K0, while the largest factor l hits K.
    largest = (K0-B)*(K1-K0)/((1-B-K0)*K0*K1)
    rectangle_lower = (H1-H0)*(S1-S0)/(H1*S1*(1-H0-S0))
    removed = (near+interior+largest+rectangle_lower)/core[1]
    assert removed > Q(".10419") and interior > Q(".01235214")
    for label, bounds in (
        ("lower sieve minus first half tag", base),
        ("separated half tag", tag),
        ("J_c", core),
        ("rectangle upper bound", (rectangle, rectangle)),
        ("net margin certified lower bound", (balance, balance)),
        ("removed angular fraction certified lower bound", (removed, removed)),
    ):
        show(label, *bounds)
    # The separate one-band variant uses the residual angular mass and cutoff X^(2/7).
    allowance = Q("1.9635")
    alt_margin = base[0]-A*allowance*(core[1]-near)/(4*DENSITY)
    assert alt_margin > Q(".0000057")
    steps = 128
    dx = Q(1, 2*steps)
    rough_model_upper = 1+log_bounds(Q(2))[1]
    for j in range(1, steps+1):
        t = 3+j*dx
        rough_model_upper += dx*(1+log_bounds(t-2)[1])/(t-1)
    assert rough_model_upper < allowance
    show("one-band X^(2/7) margin lower bound", alt_margin, alt_margin)
    show("Buchstab 7/2 model upper bound", rough_model_upper, rough_model_upper)


def prime_table(limit):
    table = bytearray([1])*(limit+1)
    table[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if table[p]:
            table[p*p::p] = bytes(1+(limit-p*p)//p)
    return table


def factors(n, primes):
    out = []
    for p in primes:
        if p*p > n:
            break
        while n % p == 0:
            out.append(p)
            n //= p
    if n > 1:
        out.append(n)
    return out


def hl_stock(k, x, width, table, cutoff=100000):
    """Fixed-point Euler product. The omitted tail is in [1-20/cutoff,1]."""
    lower = upper = SCALE
    for p in range(7, cutoff+1):
        if table[p]:
            local = Q((p-k)*p**(k-1), (p-1)**k)
            assert 0 < local < 1
            lower = floor_scaled(Q(lower, SCALE)*local)
            upper = ceil_scaled(Q(upper, SCALE)*local)
    coefficient = Q(width, 30)*Q(4, 5)*Q(15, 4)**k
    log_lo, log_hi = log_bounds(Q(x))
    return (coefficient*Q(lower, SCALE)*(1-Q(20, cutoff))/log_hi**k,
            coefficient*Q(upper, SCALE)/log_lo**k)


def finite_experiment():
    x = 4734685
    lo, hi = 5*x//6, 7*x//8
    table = prime_table(hi+16)
    small = [p for p in range(2, isqrt(hi+16)+1) if table[p]]
    known_u = 808361
    assert table[known_u] and table[5*known_u-2]
    assert factors(5*known_u-6, small) == [61, 173, 383]
    assert factors(5*known_u+6, small) == [31, 241, 541]
    assert factors(5*known_u-8, small) == [1049, 3853]
    assert factors(5*known_u+4, small) == [647, 6247]
    assert 647**5 > x**2
    lx = log_bounds(Q(x))
    assert lx[1]/log_bounds(lx[0])[0]**2 < 7

    def in_core(r):
        return r**20 >= x**3 and r**125 < x**41

    def enumerate_row(shift, wheel, sign, deleted=frozenset()):
        forward, rough = set(), {}
        left = lo+shift
        right = hi+shift
        # The single global acceptance mask is applied to all three prime forms.
        def accepted(p):
            return table[p] and p not in deleted

        for m in range(left+1+(wheel-left-1)%30, right+1, 30):
            u = (m+6*sign)//5
            if not (accepted(u) and accepted(5*u-2)):
                continue
            if accepted(m-2):
                forward.add(u)
            r_factors = factors(m, small)
            if len(r_factors) != 3:
                continue
            r, s, t = r_factors
            if in_core(r) and s**3 >= x and factors(m-2, small)[0]**5 > x**2:
                rough[u] = 1 if s == t else 2
        return forward, rough

    rows = ((2, 19, 1), (8, 1, -1))
    original = [enumerate_row(*row) for row in rows]
    # Second count of the enlarged stock, by multiplication of sorted prime labels.
    for (shift, wheel, sign), (_, counted) in zip(rows, original):
        labelled = {}
        for r in small:
            if not in_core(r):
                continue
            for s in small:
                if s**3 < x:
                    continue
                if r*s*s > hi+shift:
                    break
                for t in range(max(s, (lo+shift)//(r*s)+1), (hi+shift)//(r*s)+1):
                    m = r*s*t
                    if m % 30 != wheel or not table[t]:
                        continue
                    u = (m+6*sign)//5
                    if table[u] and table[5*u-2] and factors(m-2, small)[0]**5 > x**2:
                        labelled[u] = 1 if s == t else 2
        assert labelled == counted

    forward_union = original[0][0] | original[1][0]
    deleted = (original[0][1].keys() | original[1][1].keys())-forward_union
    assert known_u in deleted and all(table[u] for u in deleted)
    thinned = [enumerate_row(*row, deleted) for row in rows]
    assert tuple(len(row[0]) for row in original) == (72, 61)
    for (old_forward, _), (new_forward, _) in zip(original, thinned):
        assert old_forward == new_forward
    old_weights = tuple(Q(sum(r.values()), 2) for _, r in original)
    new_weights = tuple(Q(sum(r.values()), 2) for _, r in thinned)
    assert old_weights == (Q(11, 2), Q(6)) and new_weights == (Q(3, 2), Q(4))
    # Check every possible role of every deleted prime in any positive triple, at any scale.
    def is_forward_core(u):
        return (u % 6 == 5 and table[u] and table[5*u-2]
                and (table[5*u-8] or table[5*u+4]))

    for prime in deleted:
        assert not is_forward_core(prime)
        for offset in (-8, -2, 4):
            if (prime-offset) % 5 == 0:
                assert not is_forward_core((prime-offset)//5)

    n3 = hl_stock(3, x, hi-lo, table)
    n4 = hl_stock(4, x, hi-lo, table)
    core = triple_integral(A, OLD_HIGH)
    threshold = CHI*n4[0]*core[0], CHI*n4[1]*core[1]
    assert DENSITY*n3[1] < 61 and 4 < threshold[0] <= threshold[1] < Q(11, 2)

    def residual_weight(record, sign):
        def above(p, exponent):
            return p**exponent.denominator >= x**exponent.numerator

        def inside(p, left, right):
            return above(p, left) and not above(p, right)

        weight = 0
        for u, multiplicity in record.items():
            r, s, t = factors(5*u-6*sign, small)
            if above(s, B) and not inside(s, K0, K1) and not inside(t, K0, K1):
                if not (inside(r, H0, H1) and inside(s, S0, S1)):
                    weight += multiplicity
        return Q(weight, 2)

    old_residual, new_residual = [
        tuple(residual_weight(record, row[2]) for (_, record), row in zip(records, rows))
        for records in (original, thinned)
    ]
    assert old_residual == (Q(7, 2), Q(6)) and new_residual == (Q(3, 2), Q(4))
    show("finite N3*", *n3)
    show("finite 1.43 J_c N4*", *threshold)
    print(f"X={x}, forward=(72,61), removed_core_primes={sorted(deleted)}, "
          f"rough={old_weights} -> {new_weights}")
    print(f"residual_on_new_region={old_residual} -> {new_residual}")
    # Additional physical targets with a nonempty low sieve at the shared point.
    for choice, shift, sign in (("A", 2, 1), ("B", 8, -1)):
        m = 5*known_u-6*sign
        q = m-shift
        n = x+x//2+1
        while n % 6 != 4 or ((n%5 in (1, 3, 4)) != (choice=="A")) or gcd(
                (n-q)*(n-q+2), 7*11*13*17*19) != 1:
            n += 1
        assert lo < q <= hi and n <= 2*x
        print(f"row={choice} u={known_u} q={q} left_clean_through_19_target={n}")


if __name__ == "__main__":
    certificate()
    finite_experiment()
