"""Rational bounds for one five-prime residual with k-1 other primality tests."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import factorial, lcm, prod


def integrate(depth=9, shortening=Q(0), max_k=3):
    unit = 1_200_000 * 2**depth
    assert (unit*shortening).denominator == 1 and 0 <= shortening < Q(1, 5)
    precision = 10**12
    b = Q(1361, 100_000)
    costs = (3, 6, 4, 2)
    volume = (5*b)**4 / (5*factorial(4)*prod(costs))
    vertices = [(unit//5,)*5]
    for j, cost in enumerate(costs, 1):
        amount = unit * b / cost
        assert amount.denominator == 1
        shift = int(amount)
        vertices.append((unit//5+(5-j)*shift,)*j + (unit//5-j*shift,)*(5-j))

    @lru_cache(None)
    def values(vertex, denominator, upward):
        result = []
        shifted = vertex[0]-int(denominator*shortening)
        for k in range(1, max_k+1):
            divisor = prod(vertex[1:]) * shifted**k
            numerator = precision * denominator**(k+4)
            result.append((numerator + (divisor-1 if upward else 0)) // divisor)
        return result

    upper_sum = [0]*max_k
    lower_sum = [0]*max_k
    stack = [(vertices, depth)]
    while stack:
        cell, levels = stack.pop()
        if not levels:
            centre_sum = tuple(map(sum, zip(*cell)))
            lower = values(centre_sum, 5*unit, False)
            for k in range(max_k):
                lower_sum[k] += lower[k]
                upper_sum[k] += sum(values(v, unit, True)[k] for v in cell)
            continue
        def edge_length(ij):
            i, j = ij
            return sum((a-bb)**2 for a, bb in zip(cell[i], cell[j]))
        i, j = max(combinations(range(5), 2), key=edge_length)
        assert all((a+b)%2 == 0 for a, b in zip(cell[i], cell[j]))
        mid = tuple((a+b)//2 for a, b in zip(cell[i], cell[j]))
        for index in (i, j):
            child = cell.copy()
            child[index] = mid
            stack.append((child, levels-1))
    return [(volume*lo/(2**depth*precision), volume*hi/(5*2**depth*precision))
            for lo, hi in zip(lower_sum, upper_sum)]



def series_integrals(degree=30, shortening=Q(0), max_k=3):
    """Integrate the Taylor coefficients in four standard simplex coordinates."""
    from math import comb

    b = Q(1361, 100_000)
    costs = (3, 6, 4, 2)
    volume = (5*b)**4 / (5*factorial(4)*prod(costs))
    centre = Q(1,5)-shortening
    assert centre > 0
    directions = [
        [b/cost * (5-j if i <= j else -j)
         for j, cost in enumerate(costs, 1)] for i in range(1, 6)
    ]
    normalized = [[5*x for x in row] for row in directions[1:]]
    normalized += [[x/centre for x in directions[0]]] * max_k
    denominator = lcm(*(x.denominator for row in normalized for x in row))
    rows = [[int(denominator*x) for x in row] for row in normalized]
    theta = Q(max(abs(a) for row in rows for a in row), denominator)
    powers = [(i, j, k, n-i-j-k)
              for n in range(degree+1) for i in range(n+1)
              for j in range(n-i+1) for k in range(n-i-j+1)]
    indices = {m: i for i, m in enumerate(powers)}
    neighbors = []
    moments = []
    for m in powers:
        ns = []
        for j, degree_j in enumerate(m):
            if not degree_j:
                continue
            pred = list(m)
            pred[j] -= 1
            ns.append((j, indices[tuple(pred)]))
        neighbors.append(ns)
        moments.append(prod(factorial(v) for v in m))
    coefficients = [0]*len(powers)
    coefficients[0] = 1
    result = []
    for count, row in enumerate(rows, 1):
        # Divide the previous polynomial series by one plus the given linear form.
        for i, parents in enumerate(neighbors):
            coefficients[i] -= sum(row[j]*coefficients[t] for j, t in parents)
        if count < 5:
            continue
        totals = [0]*(degree+1)
        for m, num, weight in zip(powers, coefficients, moments):
            totals[sum(m)] += num*weight
        average = sum(Q(24*num, denominator**n*factorial(n+4))
                      for n, num in enumerate(totals))
        ratio = theta * Q(degree+count+1, degree+2)
        assert ratio < 1
        tail = comb(degree+count, count-1)*theta**(degree+1)/(1-ratio)
        factor = volume * 5**4 / centre**(count-4)
        result.append((factor*(average-tail), factor*(average+tail)))
    return result


if __name__ == '__main__':
    paper_kappa = (Q(93307088324061, 10**18), Q(46653544162031, 5*10**17))
    for alpha in (Q(1), Q(954385, 10**6), Q(9, 10)):
        h = 1-alpha
        bounds = integrate(shortening=h, max_k=6)
        fine = series_integrals(shortening=h, max_k=6)
        for k, ((lo, hi), (low_refined, high_refined)) in enumerate(zip(bounds, fine), 1):
            multiplier = 24 if k == 1 else 24 * 2**k * factorial(k)
            assert lo < low_refined <= high_refined < hi
            if k == 1 and h == 0:
                assert paper_kappa[0] < multiplier*low_refined
                assert multiplier*high_refined < paper_kappa[1]
            a, b = multiplier*low_refined, multiplier*high_refined
            print('alpha', alpha, 'k', k, 'lower and upper in units 1e-20:',
                  a*10**20//1, -(-b*10**20//1))


