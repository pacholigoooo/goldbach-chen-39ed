"""Integer enclosures for a prime center and a four-factor norm at distance six."""

from fractions import Fraction as Q
from dataclasses import dataclass
from math import isqrt


SCALE = 10**15
@dataclass(frozen=True)
class Window:
    a: Q
    b0: Q
    b: Q
    level: Q
    d_split: Q
    rank: int


FOUR = Window(Q('.036'), Q('.136'), Q('.374'), Q('.4998'), Q('.115'), 4)
FIVE = Window(Q('.020'), Q('.253'), Q('.380'), Q('.480'), Q('.058'), 5)
DESIGNATED = Window(Q('.018'), Q('.207'), Q('.375'), Q('.466'), Q('.054'), 5)
SIX_NINE = Window(Q('.012'), Q('.271'), Q('.375'), Q('.460'), Q('.036'), 6)
SEVEN_EIGHT = Window(Q('.004'), Q('.208'), Q('.380'), Q('.430'), Q('.014'), 7)
TOTAL_LEVEL = Q('.4998')
V_CUT = Q('.0065')


def ceil_div(n, d):
    return -((-n)//d)


def grid_point(value, mesh):
    n = value*mesh
    assert n.denominator == 1
    return n.numerator


def log_scaled(n, d):
    """Outward log bounds via the atanh series, for 1 <= n/d <= 5."""
    assert d <= n <= 5*d
    s = SCALE
    zl = (n-d)*s//(n+d)
    zu = ceil_div((n-d)*s, n+d)
    zl2, zu2 = zl*zl//s, ceil_div(zu*zu, s)
    pl, pu, lo, hi = zl, zu, 0, 0
    for odd in range(1, 82, 2):
        lo += (2*pl)//odd
        hi += ceil_div(2*pu, odd)
        pl = pl*zl2//s
        pu = ceil_div(pu*zu2, s)
    hi += ceil_div(2*pu*s, 83*(s-zu2))
    return lo, hi


def arsinh_root(i, mesh):
    s = SCALE
    first = isqrt(i*s*s//mesh)
    second = isqrt((i-mesh)*s*s//mesh)
    return log_scaled(first+second, s)[0], log_scaled(first+second+2, s)[1]


def forward(case, mesh):
    """Normalized half-dimensional f,F. Bounds use monotonicity of sqrt(s)f,F."""
    s = SCALE
    d_inert = case.level-case.d_split
    ratios = (case.d_split/case.a, d_inert/case.b0)
    top = max(ceil_div(v.numerator*mesh, v.denominator) for v in ratios)
    flo, fhi = [0]*(top+1), [0]*(top+1)
    ulo, uhi = [s]*(top+1), [s]*(top+1)
    for i in range(mesh+1, min(2*mesh, top)+1):
        flo[i], fhi[i] = arsinh_root(i, mesh)
    for i in range(2*mesh, top):
        root_lo = isqrt(i*(i-mesh)*s*s)
        root_hi = isqrt((i+1)*(i+1-mesh)*s*s)+1
        flo[i+1] = flo[i]+ulo[i-mesh]*s//(2*root_hi)
        fhi[i+1] = fhi[i]+ceil_div(uhi[i+1-mesh]*s, 2*root_lo)
        ulo[i+1] = ulo[i]+flo[i-mesh]*s//(2*root_hi)
        uhi[i+1] = uhi[i]+ceil_div(fhi[i+1-mesh]*s, 2*root_lo)
    lo = [v.numerator*mesh//v.denominator for v in ratios]
    hi = [ceil_div(v.numerator*mesh, v.denominator) for v in ratios]
    bracket = flo[lo[0]]*ulo[lo[1]]+flo[lo[1]]*ulo[lo[0]]-uhi[hi[0]]*uhi[hi[1]]
    assert bracket > 0
    ds = case.d_split*d_inert
    root = isqrt(ds.numerator*s*s//ds.denominator)+1
    # pi < 355/113 follows from Machin's identity and alternating arctangents.
    def atan_bound(inv, terms):
        return sum(((-1)**i)*Q(1, (2*i+1)*inv**(2*i+1)) for i in range(terms))
    assert 16*atan_bound(5, 7)-4*atan_bound(239, 2) < Q(355,113)
    lower = 4*113*bracket//(355*root)
    # A deliberately coarse pi > 3.14 also suffices for this extra upper bound.
    assert 16*atan_bound(5, 6)-4*atan_bound(239, 3) > Q(314,100)
    upper = ceil_div(400*uhi[hi[0]]*uhi[hi[1]], 314*(root-1))
    return lower, upper


def split_denominator(a, mesh, top):
    """Enclose G_s(u)/u for u=i/mesh. The unnormalized G_s is increasing."""
    s = SCALE
    start = grid_point(a, mesh)
    lo, hi = [s]*(top+1), [s]*(top+1)
    for i in range(start, top):
        den = 2*i*(i+1)
        lo[i+1] = lo[i]-ceil_div((i+1-start)*hi[i+1-start], den)
        hi[i+1] = hi[i]-(i-start)*lo[i-start]//den
    return lo


def middle(case, mesh, extra_cut=Q(0), total_level=None, second_moment=False):
    s = SCALE
    level = grid_point(case.level if total_level is None else total_level, mesh)
    extra = grid_point(extra_cut, 2*mesh)
    begin, end = grid_point(case.b0, mesh), grid_point(case.b, mesh)
    split_cut = grid_point(case.a, 2*mesh)
    split = split_denominator(case.a, 2*mesh, level-begin)
    total = 0
    for i in range(begin, end):
        # R=(level-i-1)/(2 mesh) is the minimum radius in this cell.
        r = level-i-1
        lower = r*split[r]//(2*mesh)
        if r > 2*i:
            log_hi = log_scaled(r, 2*i)[1]
            lower -= ceil_div(r*log_hi-(r-2*i)*s, 4*mesh)
        assert lower > 0
        assert r > extra
        if second_moment:
            # In this application R <= x. Use E[Y] <= v and E[Y^2] <= 3 v^2/2.
            assert r <= 2*i
            factor = max(4*r*(r-extra), 4*r*r-2*extra*(r+split_cut)-3*extra*extra)
            total += ceil_div(4*s*s*r*r, 2*i*lower*factor)
        else:
            total += ceil_div(s*s*r, 2*i*lower*(r-extra))
    return total


def upper_integral(values, j, start):
    return ceil_div(values, j-1) if j > start else 0


def reverse(case, mesh, effective_level=None):
    """Upper integrals for nondecreasing z times the symmetric angular densities."""
    s = SCALE
    a, b = grid_point(case.a, mesh), grid_point(case.b, mesh)
    cumulatives = [[0]*(mesh+1) for _ in range(3)]
    v2 = 0
    for j in range(1, mesh+1):
        p0, p1, p2 = cumulatives
        v0 = s//2+ceil_div(p0[j-a], 2) if j >= a else 0
        v1 = s+p0[j-b]+ceil_div(p1[j-a], 2) if j >= b else 0
        v2 = p1[j-b]+ceil_div(p2[j-a], 2) if j >= 2*b else 0
        for p, value, start in ((p0, v0, a), (p1, v1, b), (p2, v2, 2*b)):
            p[j] = p[j-1]+upper_integral(value, j, start)
    previous = cumulatives[0]
    del cumulatives, p0, p1, p2, p
    for rank in range(2, case.rank+2):
        current = [0]*(mesh+1)
        high_rank = 0
        for j in range(rank*a, mesh+1):
            high_rank = ceil_div(previous[j-a], 2)
            current[j] = current[j-1]+upper_integral(high_rank, j, rank*a)
        previous = current
    factor = Q(1, 2)/(case.level if effective_level is None else effective_level)
    return tuple(ceil_div(x*factor.numerator, factor.denominator) for x in (2*v2, 8*high_rank))


def exp_euler_constant():
    """Harmonic sums bracket gamma, then the exponential series brackets exp(gamma)."""
    s, m = SCALE, 2**16
    log_lo, log_hi = log_scaled(2, 1)
    lo = sum(s//i for i in range(1, m+1))-16*log_hi-ceil_div(s, m)
    hi = sum(ceil_div(s, i) for i in range(1, m+1))-16*log_lo
    assert 0 < lo < hi < s
    term_lo = term_hi = sum_lo = sum_hi = s
    for j in range(1, 25):
        term_lo = term_lo*lo//(j*s)
        term_hi = ceil_div(term_hi*hi, j*s)
        sum_lo += term_lo
        sum_hi += term_hi
    return sum_lo, sum_hi+ceil_div(term_hi, 12)


def linear_sieve(ratio, mesh):
    s = SCALE
    top = grid_point(ratio, mesh)
    fl, fh = [0]*(top+1), [0]*(top+1)
    ul, uh = [s]*(top+1), [s]*(top+1)
    for i in range(2*mesh, top):
        fl[i+1] = fl[i]+ul[i-mesh]//(i+1-mesh)
        fh[i+1] = fh[i]+ceil_div(uh[i+1-mesh], i-mesh)
        if i >= 3*mesh:
            ul[i+1] = ul[i]+fl[i-mesh]//(i+1-mesh)
            uh[i+1] = uh[i]+ceil_div(fh[i+1-mesh], i-mesh)
    exp_lo, exp_hi = exp_euler_constant()
    return (2*exp_lo*fl[top]*mesh//(s*top),
            2*exp_lo*ul[top]*mesh//(s*top),
            ceil_div(2*exp_hi*uh[top]*mesh, s*top))


def show(value):
    sign = '-' if value < 0 else ''
    whole, fraction = divmod(abs(value), SCALE)
    return f'{sign}{whole}.{fraction:015d}'


def check_fixed_wheel_examples():
    from CheckPhysicalJointLambda2 import factors, primes_up_to

    x, n = 100_000_000, 150_000_124
    primes = primes_up_to(isqrt(2*x+8))
    assert x+x//2 < n <= 2*x and n % 30 == 4 and n % 7 not in (2, 4)
    for q, expected_u, expected_v, expected_p2 in (
        (84_102_197, [11, 73, 20947], [59, 839, 1699], [79, 834151]),
        (84_261_797, [16852361], [1279, 65881], [65738329]),
    ):
        p, t, u, v = n-q, q+6, (q+8)//5, q+2
        assert q % 4200 == 1397 and (q, t) == (5*u-8, 5*u-2)
        assert 5*x//6 < q < t <= 7*x//8
        fs = [factors(z, primes) for z in (p, p+2, q, t, 5*u, v)]
        assert fs == [[p], expected_p2, [q], [t], sorted([5]+expected_u), expected_v]
        all_primes = sum(fs, [])
        assert len(all_primes) == len(set(all_primes))
        print('fixed-wheel example', n, q, 'Omega(U), Omega(V)', len(expected_u), len(expected_v))


if __name__ == '__main__':
    check_fixed_wheel_examples()
    for case, threshold in ((FOUR, Q('.00324')), (FIVE, Q('.40'))):
        base, base_upper = forward(case, 40000)
        debit = middle(case, 100000)
        inert, many = reverse(case, 100000)
        result = base-debit-inert-many
        print('rank', case.rank, 'base lower, marked upper, two inert upper, high rank upper, net lower, base upper')
        print(*(show(x) for x in (base, debit, inert, many, result, base_upper)))
        assert result > threshold*SCALE
    for case, v, improved, threshold in (
        (DESIGNATED, V_CUT, False, Q('.355')),
        (SIX_NINE, Q('.0085'), True, Q('.65')),
        (SEVEN_EIGHT, Q('.015'), True, Q('1.23')),
    ):
        base, base_upper = forward(case, 40000)
        linear_mesh = 25500 if improved else 20000
        vf, vF_lo, vF_hi = linear_sieve((TOTAL_LEVEL-case.level)/v, linear_mesh)
        assert base_upper < (30 if improved else 17)*SCALE
        assert vF_hi < (Q('1.2') if improved else Q('1.1'))*SCALE
        joint = (base*vF_lo-base_upper*(vF_hi-vf))//SCALE
        debit = middle(case, 100000, v, TOTAL_LEVEL, improved)
        inert, many = reverse(case, 100000, TOTAL_LEVEL-2*v)
        before_v = joint-debit-inert-many
        print('designated V, t rank', case.rank, 'starting lower, marked upper, two inert upper, high t rank upper, before V debit')
        print(*(show(x) for x in (joint, debit, inert, many, before_v)))
        assert before_v > threshold*SCALE
