"""Independent rational audit of the J=10, K=12, Y=.0815 intersection."""

from fractions import Fraction as F
from functools import cache
from math import comb, factorial, inf, nextafter

U = 10**9
STEP = 2000
# Exponents c=9/2000, Y=163/2000 and a=196/2000.
C, Y, A = 9, 163, 196
LEVEL = F(24999, 50000)
EULER_HI = F(17810724185, 10**10)


def harmonic_upper(i):
    # log((i+1)/i) = 2 atanh(1/(2i+1)).
    x = F(1, 2*i+1)
    head = sum(x**j / j for j in range(1, 16, 2))
    remainder = x**17 / (17*(1-x*x))
    return (2*U*(head+remainder)).__ceil__()


def angle_rows(marks):
    # Coefficients are nonnegative. Evaluating a truncated polynomial at
    # radix 2^400, then reducing modulo radix-1, sums the retained digits.
    radix = 1 << 400
    assert sum(marks)**11 < radix-1
    nmax = STEP-C+1
    mask = radix**nmax-1
    small = sum(x << (400*j) for j,x in enumerate(marks) if j < Y-C)
    large = sum(x << (400*j) for j,x in enumerate(marks) if j >= Y-C)
    low, high = [1], [1]
    for _ in range(11):
        low.append((low[-1]*small) & mask)
        high.append((high[-1]*large) & mask)

    def through(polynomial, last):
        return (polynomial & ((1 << (400*(last+1)))-1)) % (radix-1)

    rows = []
    for r in (11, 12):
        count = r-1
        max_index = STEP-r*C
        face = STEP-Y-count*C
        row = [F(0)]*(r+1)
        for h in range(r):
            poly = low[h]*high[count-h]
            den = factorial(h)*factorial(count-h)*U**count
            row[h] += F(through(poly,min(face,max_index)),den)
            row[h+1] += F(through(poly,max_index)-through(poly,face-count-1),den)
        rows.append(row)
    return rows


RHO_SCALE = 10**12
rho_lo = [RHO_SCALE]*(STEP+1)
rho_hi = rho_lo.copy()
for j in range(STEP+1, 3*STEP+1):
    # Integrate -rho(x-1)/x over one cell using the two endpoints.
    rho_lo.append(max(0,rho_lo[-1]-(rho_hi[j-1-STEP]+j-2)//(j-1)))
    rho_hi.append(rho_hi[-1]-rho_lo[j-STEP]//j)
mass = [0]
moment = [0]
for j,v in enumerate(rho_lo[1:]):
    mass.append(mass[-1]+v)
    moment.append(moment[-1]+(2*j+1)*v)


def integral(d, partial):
    j = (d*STEP).__floor__()
    if not partial:
        d = F(j,STEP)
    answer = d*F(mass[j],STEP*RHO_SCALE)-F(moment[j],2*STEP**2*RHO_SCALE)
    return answer+(d-F(j,STEP))**2*rho_lo[j+1]/(2*RHO_SCALE)


@cache
def fee(radius,b,partial):
    a,c = F(A,STEP),F(C,STEP)
    cube = sum(sign*max(0,radius-d)**3 for sign,d in ((1,0),(-1,a),(-1,b),(1,a+b)))/(6*a*b)
    sq = (radius**3-max(0,radius-b)**3)/(3*b)
    weak = EULER_HI**3*c/cube
    strong = 2*EULER_HI**3*a*c/sq
    if radius>b:
        area=integral((radius-b)/a,partial)
        if area:
            weak=min(weak,EULER_HI**2*c/(a*area))
        strong=min(strong,2*EULER_HI**2*a*c/(radius-b)**2)
    if radius>a+b:
        weak=min(weak,EULER_HI*c/(radius-a-b))
    return (weak+strong)*c/(2*b)


def thresholds(labels):
    # Direct convolution over integer sums of the upper grid indices.
    incl,exact=[],[]
    distribution=[1]
    for k in range(7):
        assert k*F(Y,STEP)+F(1,10000)<LEVEL
        rates=[]
        for b in (C,Y):
            val=F(0)
            for s,num in enumerate(distribution):
                radius=(LEVEL-F(s+k*(C+1),STEP))/2
                cost=fee(radius,F(b,STEP),partial=(k==0 and b==C))
                if k:
                    cost=F((cost*U).__ceil__(),U)
                val+=num*cost
            rates.append(val/(U**k*factorial(k)))
        incl.append(rates[0])
        exact.append(rates[1])
        if k<6:
            nxt=[0]*(len(distribution)+len(labels)-1)
            for i,num in enumerate(distribution):
                for j,weight in enumerate(labels):
                    nxt[i+j]+=num*weight
            distribution=nxt
    bounds=[min(incl[k]/comb(i,k) for k in range(min(i,6)+1)) for i in range(13)]+[F(0)]
    for i in reversed(range(7)):
        bounds[i]=min(bounds[i],exact[i]+bounds[i+1])
    return bounds


if __name__ == "__main__":
    marks=[harmonic_upper(i) for i in range(C,STEP)]
    rows=angle_rows(marks)
    costs=thresholds(marks[:Y-C])
    totals=[sum(m*(costs[i]+costs[i+1]) for i,m in enumerate(row)) for row in rows]
    for r,total in zip((11,12),totals):
        print("r",r,"fee ceiling / 1e18",(total*10**18).__ceil__())
    total=sum(totals)
    print("total fee ceiling / 1e18",(total*10**18).__ceil__())
    assert total < F(8611128574830032,10**18)

    # The two full certificate runs print the correctly rounded binary64
    # approximation of each Fraction. Its predecessor is a lower enclosure.
    # Use a decimal upper enclosure of the independently computed joint fee.
    rows = [
        ("adaptive", ["0.0054658649388997105", "0.001301439800006536",
         "7.747141282995195e-05", "0.004631203403549543"],
         F((total*10**18).__ceil__(),10**18), F(2864850980,10**12)),
        ("prescribed", ["-0.0071589955327200725", "0.0029542097177596783",
         "1.4210048083013124e-06", "0.0042948304834645535"],
         F(0), F(91465673,10**12)),
    ]
    for name, columns, upper_fee, claim in rows:
        lower = sum(F.from_float(nextafter(float(x),-inf)) for x in columns)-upper_fee
        print(name, "net floor / 1e18", (lower*10**18).__floor__())
        assert lower*10**18 != (lower*10**18).__floor__()
        assert lower > claim
