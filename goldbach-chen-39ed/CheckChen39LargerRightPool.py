"""An exact Krylov test on the ordinary Maynard simplex and the companion debit."""

from bisect import insort
from collections import Counter, defaultdict
from fractions import Fraction as Q

from CheckChen39LargeSimplex import divisor_score


def next_degree(states, k):
    """On an averaged divided-power monomial, integrate and re-expand one slot."""
    result = defaultdict(int)
    for (slack, part), coefficient in states.items():
        choices = Counter(part)
        choices[0] = k-len(part)
        for active, copies in choices.items():
            if copies == 0:
                continue
            other = list(part)
            if active:
                other.remove(active)
            exponent = slack+active+1
            weight = coefficient*copies
            result[exponent,tuple(other)] += weight
            for j in range(1,exponent+1):
                new_part = other.copy()
                insort(new_part,j)
                result[exponent-j,tuple(new_part)] += weight
    return result


def krylov_moments(k, degree):
    states = {(0,()):1}
    values = [Q(1)]
    denominator = 1
    for d in range(degree):
        denominator *= k+d+1
        numerator = sum(c*((k-1)*slack+2*k+d) for (slack,_),c in states.items())
        values.append(Q(numerator,denominator))
        if d+1 < degree:
            states = next_degree(states,k)
            assert sum(states.values()) == numerator
    return values


def first_negative_pivot(moments, threshold):
    """A negative Schur pivot after positive pivots certifies a negative direction."""
    k = len(moments)//2
    mat = [[threshold*moments[i+j]-moments[i+j+1] for j in range(k)] for i in range(k)]
    for j in range(k):
        pivot = mat[j][j]
        if pivot < 0:
            return j+1
        assert pivot > 0, "A zero pivot needs a separate minor."
        for i in range(j+1,k):
            ratio = mat[i][j]/pivot
            for col in range(i,k):
                value = mat[i][col]-ratio*mat[j][col]
                mat[i][col] = mat[col][i] = value
    raise AssertionError("No negative direction at this threshold")


if __name__ == "__main__":
    # In dimension one the simplex operator on the constant function is the identity.
    assert krylov_moments(1,5) == [Q(1)]*6
    size = 256
    threshold = Q("4.78")
    moments = krylov_moments(size,49)
    hit = first_negative_pivot(moments,threshold)
    radius, width, extra = Q(".24987"), Q(".08"), Q(".305")
    assert 2*radius*(1+extra+width/3) < Q(2,3)
    face_width = extra+(1-width)*threshold/size
    net = divisor_score(size,threshold,radius,width,face_width,9,19,2)
    assert net > Q(".00421")
    print("dimension",size,"first negative pivot",hit,"M >",threshold,
          "squarefree companion Omega cap",18,"exact net",net,flush=True)

