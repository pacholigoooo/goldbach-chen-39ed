"""Rational lower and upper costs for independent switched residual tails."""
from fractions import Fraction as Q
from math import ceil, comb, factorial, floor
from CheckThreeResidualTails import cumulative


C = Q(3, 40)
G = 2000
S = 10**6


def angle(k, upper, cutoff=C):
    low = int(cutoff*G)
    assert Q(low,G)==cutoff
    n = G-k*low
    if upper:
        poly = [ceil(Q(S*G,low+j)) for j in range(n+1)]
    else:
        poly = [S*G//(low+j+1) for j in range(n+1)]
    power = poly
    for _ in range(1,k):
        power = [sum(poly[j]*power[i-j] for j in range(i+1)) for i in range(n+1)]
    mass = sum(power[n-j]*sum((-1)**i*comb(k,i)*(j-i)**(k-1) for i in range(j+1))
               for j in range(1,k) if n>=j)
    return Q(mass,S**k*G**(k-1)*factorial(k-1)*factorial(k))


def price(level, upper):
    a = level/(2*C)
    assert 3<a<4
    n = 200
    i1 = i2 = Q(0)
    for j in range(n):
        l, r = 1+(a-1)*j/n, 1+(a-1)*(j+1)/n
        i1 += ((a-l)**4-(a-r)**4)/(4*(l if upper else r))
        l, r = 2+(a-2)*j/n, 2+(a-2)*(j+1)/n
        vol = ((a-l)**4-(a-r)**4)/4
        # x+y=t, x,y>=1: 4/t^2 <= 1/(xy) <= 1/(t-1).
        i2 += vol*((l-2)*4/r**2 if upper else (r-2)/(l-1))
    denom = a**3 - 2*i1 + 2*i2
    if upper:
        denom -= Q(4,3)*(a-3)**6/120
        return Q(3391,100)/denom
    return Q(3389,100)/denom


def main():
    pi_lo = price(Q(1,2),False)
    pi_hi = price(Q(".4993"),True)
    print("price bounds, scaled by 10^9",floor(pi_lo*10**9),ceil(pi_hi*10**9))
    lo,hi = {},{}
    for k in range(5,14):
        theta = Q(".9999")
        lo[k]=angle(k,False)*((theta-k*C)/(1-k*C))**(k-1)
        hi[k]=angle(k,True)*Q(1002,1000)
    print("scaled 10^12: k and scale-adjusted lower, upper angles")
    for k in lo:
        print(k,floor(lo[k]*10**12),ceil(hi[k]*10**12))
    three_floor = 3*pi_lo*sum(lo[k] for k in (6,7,8))
    hypothetical_floor = three_floor - 3*Q(".028966944")
    full_upper = 3*pi_hi*sum(hi[k] for k in range(6,14))
    fourth_upper = pi_hi*(sum(hi[k] for k in range(5,14))+2*sum(hi[k] for k in range(7,14)))
    print("independent floor for all P5 and optimistic floor (1e-9):",
          floor(three_floor*10**9),floor(hypothetical_floor*10**9))
    print("one P4 rank-five-only floor (1e-9)",floor(pi_lo*lo[5]*10**9))
    print("upper prices (1e-9), all P5 and specified P4 + two P6:",
          ceil(full_upper*10**9),ceil(fourth_upper*10**9))
    assert hypothetical_floor > Q(".120595862")
    # For theta>=.9999, .22/theta < .221. Cell 145 includes [.220,.221).
    high_min = angle(6,True,Q(".115"))
    low_max = cumulative(6,145)
    refined = Q(".105879771") + 3*Q("1.002")*pi_hi*(high_min+low_max)
    print("sixth-rank escaped-angle costs (1e-12)",
          ceil(high_min*10**12),ceil(low_max*10**12))
    print("overall anchored upper price (1e-9)",ceil(refined*10**9))
    assert refined < Q(".120595862")
    alt = Q(".105879771") + 3*Q("1.002")*pi_hi*(angle(6,True,Q(".12"))+cumulative(6,135))
    print("alternative .12/.21 upper price (1e-9)",ceil(alt*10**9))
    assert alt < Q(".117012635")


if __name__=="__main__":
    main()
