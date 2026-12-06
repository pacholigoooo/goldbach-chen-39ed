"""Three-root Selberg denominator: integer enclosure of the extra Type II shell."""
from math import comb
from fractions import Fraction as Q


S=10**14
G=10000


def cv(a,b,N,div,upper):
    out=[0]*(N+1)
    av=[(i,v) for i,v in enumerate(a) if v]
    for j,w in enumerate(b):
        if not w: continue
        for i,v in av:
            if i+j>N: break
            out[i+j]+=v*w
    add=div-1 if upper else 0
    return [(v+add)//div for v in out]


def plus(a,b,k=1):
    return [x+k*y for x,y in zip(a,b)]


def failure(bands,N,upper):
    # Positive/negative terms of the indicator that every band fails its target.
    one=[S]+[0]*N
    pos,neg=one,[0]*(N+1)
    for count,l,h in bands:
        atom=[0]*(N+1)
        for x in range(l,h):
            # Upper mass and lower abscissa, or lower mass and upper abscissa.
            if upper: atom[x]=(3*S+x-1)//x
            else: atom[x+1]=3*S//(x+1)
        p,m=one,[0]*(N+1)
        power=one
        for j in range(1,N//l+1):
            power=cv(atom,power,N,S*j,upper)
            if j<count: continue
            coeff=comb(j-1,count-1)
            if (j+count-1)%2: m=plus(m,power,coeff)
            else: p=plus(p,power,coeff)
        pos,neg=(plus(cv(pos,p,N,S,upper),cv(neg,m,N,S,upper)),
                 plus(cv(pos,m,N,S,upper),cv(neg,p,N,S,upper)))
    return pos,neg


def run(A,B,l,h,counts):
    bands=[]
    prev=l
    for k in counts:
        left=(l+k-1)//k
        right=min(h//k,prev) if bands else h
        assert left>B-A and left<right and k*left>=l and k*right<=h
        bands.append((k,left,right))
        prev=left
    pos,_=failure(bands,B,True)
    _,neg=failure(bands,B,False)
    assert pos[0]==S
    gain=sum((neg[j]-pos[j])*(max(0,B-j)**3-max(0,A-j)**3)
             for j in range(1,B+1))
    return Q(gain,S*A**3)


if __name__=="__main__":
    A,B,l,h=2497,2573,570,780
    for ds in [(1,),(1,2),(1,2,3),(1,2,3,4,5,6)]:
        gain=run(A,B,l,h,ds)
        coef=6*Q("1.783")**3*Q("1.002")*Q(".076")**2*Q(".024")/(Q(A,G)**3*(1+gain))
        print(ds,"gain down, K upper (units 1e-9):",
              (gain*10**9).__floor__(),(coef*10**9).__ceil__())
