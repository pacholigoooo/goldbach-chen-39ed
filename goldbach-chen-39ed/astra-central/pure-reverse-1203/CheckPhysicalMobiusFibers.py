"""Check real B-row signs, companion progressions, centering and Fourier truncation."""

from cmath import exp
from collections import defaultdict
from functools import lru_cache
from math import fsum, gcd, isqrt, log, pi

from CheckCentralInterior import factors, prime_table
from CheckLeftChenSwitch import Q, chen_row


X = 10**8
W = 210
A_ROW = B_ROW = 11
Y = 7
D_CENTRAL = isqrt(X)
TABLE = prime_table(isqrt(2*X)+4)
PRIMES = [i for i in range(2, len(TABLE)) if TABLE[i]]


def factor(n):
    return tuple(factors(n, PRIMES))


def prime(n):
    if n < len(TABLE):
        return n >= 2 and bool(TABLE[n])
    return factor(n) == (n,)


def right_rows():
    j0 = (5*X//6-(5*A_ROW-2))//(5*W)+1
    j1 = (7*X//8-(5*A_ROW-2))//(5*W)+1
    rows = []
    for j in range(j0, j1):
        u = A_ROW+W*j
        v = 5*u-2
        if not (prime(u) and prime(v+6)):
            continue
        companion = factor(v+8)
        if len(companion) > 2:
            continue
        t = 1 if len(companion) == 1 else companion[0]
        center = factor(v)
        plus = len(center) == 3 and len(set(center)) == 3 and Y < center[0] and center[-1] <= D_CENTRAL
        minus = len(center) == 2 and Y < center[0] <= D_CENTRAL//Y and center[-1] > D_CENTRAL
        if plus or minus:
            sign = 1 if plus else -1
            weight = log(u)*(log(v) if plus else log(center[0]))
            assert t == 1 or gcd(t, 5*W) == 1 and (v+8) % t == 0
            rows.append((j, t, sign, weight, v))
    return j0, j1, rows


@lru_cache(maxsize=None)
def left(i):
    w = B_ROW+W*i
    p = 5*w-2
    if not (X//2 < p <= X and prime(p)):
        return 0, 0.
    fs = factor(w)
    if len(fs) == 1:
        return 1, 0.
    if len(fs) == 2 and fs[0] < fs[1]:
        return 0, 2*log(fs[0])*log(fs[1])/log(w)**2
    return 0, 0.


def check_mobius(k, rows):
    n = 5*(A_ROW+B_ROW+W*k)-4
    assert X+X//2 < n <= 2*X and n % 30 == 16
    actual = u_signed = t_signed = a_signed = collision = 0.
    witnesses = defaultdict(dict)
    for j, t, sign, weight, v in rows:
        a, d = left(k-j)
        if not (a or d):
            continue
        w = B_ROW+W*(k-j)
        assert 5*w-2+v == n
        mu_w = -1 if a else 1
        mu_v = -sign
        raw = weight*(a+d)*mu_v*mu_w
        if gcd(w, v) == 1:
            actual += raw
            if t != 1:
                assert (5*w*v+8*(n+10)) % t == 0
                witnesses[t][(sign, mu_w*mu_v)] = (v,w)
        else:
            collision += raw
        u_signed += weight*sign*(a+d)
        t_signed += weight*sign*d
        a_signed += weight*sign*a
    assert abs(actual+collision-(u_signed-2*t_signed)) < 1e-8
    assert abs(a_signed-(u_signed-t_signed)) < 1e-8
    return n, a_signed, t_signed, actual, witnesses


def make_cells(j0, j1, rows, modulus=5, parts=4):
    # Finite parameters keep enough occupied lattice sites to exercise the identities.
    cells = defaultdict(list)
    pool = defaultdict(list)
    moments = defaultdict(float)

    def cell(j):
        return min((j-j0)*parts//(j1-j0), parts-1), j % modulus

    for j in range(j0, j1):
        pool[cell(j)].append(j)
    for j, t, sign, weight, _ in rows:
        moments[cell(j), t] += sign*weight
    for group, t in moments:
        if t == 1:
            cells[group, t] = pool[group]
        else:
            residue = -(5*A_ROW+6)*pow(5*W, -1, t) % t
            cells[group, t] = [j for j in pool[group] if j % t == residue]
    raw = {j:sign*weight for j, _, sign, weight, _ in rows}
    residual = [raw.get(j, 0.) for j in range(j0, j1)]
    for key, points in cells.items():
        assert points
        mean = moments[key]/len(points)
        for j in points:
            residual[j-j0] -= mean
    assert abs(fsum(residual)) < 1e-9
    return cells, pool, moments, residual


def transform(values, inverse=False):
    out = list(map(complex, values))
    n = len(out)
    assert n & (n-1) == 0 and n > 0
    rev = 0
    for i in range(1, n):
        step = n >> 1
        while rev & step:
            rev ^= step
            step >>= 1
        rev ^= step
        if i < rev:
            out[i], out[rev] = out[rev], out[i]
    width = 2
    while width <= n:
        half = width//2
        root = exp((-1 if inverse else 1)*2j*pi/width)
        for offset in range(0, n, width):
            z = 1
            for i in range(offset, offset+half):
                v = z*out[i+half]
                out[i], out[i+half] = out[i]+v, out[i]-v
                z *= root
        width *= 2
    return [v/n for v in out] if inverse else out


def main():
    low, high = Q('.1007'), Q('.3035')
    chen_lo, _ = chen_row(low, high, Q('.361'))
    g_lower = min(4*low*(1-low), 2*high*(1-high))*chen_lo
    assert g_lower > Q('.13087250763')
    assert Q(1, 700)/g_lower < Q('.010916')
    assert (Q(1, 21)-Q('.029')-Q('.010916'))/2 > Q('.00385')
    print('G lower > .13087250763, small-prime debit < .010916, signed net > .00385')
    j0, j1, rows = right_rows()
    k_mid = (7*X//4+4-5*(A_ROW+B_ROW))//(5*W)
    ks = range(k_mid-500, k_mid+501)
    signs, example, same_arm = set(), None, None
    chosen = [ks.start, k_mid, ks.stop-1]
    for k in ks:
        n, value, _, _, witnesses = check_mobius(k, rows)
        if value:
            signs.add(1 if value > 0 else -1)
        if example is None:
            for t, candidates in sorted(witnesses.items()):
                for (sign, m), pair in candidates.items():
                    if (-sign, -m) in candidates:
                        example = n, t, pair, candidates[-sign, -m]
                        chosen.append(k)
                        break
                if example is not None:
                    break
        if same_arm is None:
            for t, candidates in sorted(witnesses.items()):
                for (sign, m), pair in candidates.items():
                    if (sign, -m) in candidates:
                        same_arm = n, t, sign, pair, candidates[sign, -m]
                        chosen.append(k)
                        break
                if same_arm is not None:
                    break
    assert len(signs) == 2 and example and same_arm
    assert same_arm == (174477556, 29, -1, (83569553, 18181601), (87223553, 17450801))
    print(f"X={X}, Y={Y}, D={D_CENTRAL}, W={W}, two residue classes={A_ROW},{B_ROW}")
    print(f"right plus={sum(z[2]>0 for z in rows)}, minus={sum(z[2]<0 for z in rows)}, "
          f"actual labels={len({z[1] for z in rows})}, tested targets={len(ks)}")
    print(f"same target and companion, opposite center and product signs: {example}")
    print(f"same target, companion and center sign, opposite product signs: {same_arm}")
    cells, pool, moments, residual = make_cells(j0, j1, rows)
    i0, i1 = ks.start-j1+1, ks.stop-j0
    weights = [left(i)[1] for i in range(i0, i1)]
    size = 1 << (len(weights)+len(residual)-2).bit_length()
    left_fft = transform(weights+[0.]*(size-len(weights)))
    right_fft = transform(residual+[0.]*(size-len(residual)))
    assert abs(right_fft[0]) < 1e-8
    products = [x*y for x, y in zip(left_fft, right_fft)]
    full = transform(products, inverse=True)
    threshold = sorted(map(abs, left_fft), reverse=True)[64]
    omitted = transform([z if abs(x) <= threshold else 0.
                         for z,x in zip(products, left_fft)], inverse=True)
    energy = fsum(abs(v)**2 for v in omitted)
    bound = threshold**2*fsum(r*r for r in residual)
    assert energy <= (1+1e-9)*bound+1e-9
    for k in sorted(set(chosen)):
        n, _, signed_semi, _, _ = check_mobius(k, rows)
        exact = fsum(moments[key]*fsum(left(k-j)[1] for j in points)/len(points)
                     for key, points in cells.items())
        flat = fsum(moments[key]*fsum(left(k-j)[1] for j in (points if key[1] <= 7 else pool[key[0]]))
                    /len(points if key[1] <= 7 else pool[key[0]])
                    for key, points in cells.items())
        direct = fsum(left(k-j)[1]*c for j,c in enumerate(residual, j0))
        assert abs(signed_semi-exact-direct) < 1e-8
        assert abs(full[k-i0-j0]-direct) < 1e-7
        print(f"n={n}, signed semi={signed_semi:.5f}, exact means={exact:.5f}, "
              f"flattened means={flat:.5f}, actual residual={direct:.5f}")
    print(f"discrete frequencies={size}, retained in finite Bessel check="
          f"{sum(abs(x)>threshold for x in left_fft)}, omitted energy/bound={energy/bound:.8f}")


if __name__ == "__main__":
    main()
