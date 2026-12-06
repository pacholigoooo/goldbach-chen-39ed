"""Exact finite test: preserve the chosen bounded-factor signs and balance every layer."""

from math import isqrt


def primes(limit):
    table=bytearray(b'\x01')*(limit+1)
    table[0:2]=b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if table[p]:
            table[p*p::p]=bytes((limit-p*p)//p+1)
    return table


def verify():
    lo,hi=500000,700000
    forms=((1,2),(3,2),(5,2),(1,6),(5,6))
    mask=primes(25*hi)
    count=bytearray(hi-lo+1)
    square=bytearray(hi-lo+1)
    for p in range(2,hi+1):
        if not mask[p]:
            continue
        start=(-lo)%p
        for i in range(start,len(count),p):
            count[i]+=1
        pp=p*p
        start=(-lo)%pp
        if start<len(square):
            square[start::pp]=b'\x01'*len(square[start::pp])
    # Use a fixed center-prime, physical candidate filter as a diagnostic.
    # The equality check below uses independent complete layer sums.
    wheel=5
    cells=[(i,b) for i in range(len(forms)) for b in range(wheel)]
    protected=flips=0
    variations=[]
    for changed in (False,True):
        signs=[0]*len(count)
        private={cell:[] for cell in cells}
        forced={cell:0 for cell in cells}
        shared=[]
        for j in range(len(count)):
            m=lo+j
            if square[j]:
                continue
            live=[i for i,(d,h) in enumerate(forms) if mask[d*d*m-h]]
            fixed=count[j]<=2
            selected=count[j]==2 and mask[m-6] and (m-6)%150==47
            if fixed and not changed:
                protected+=1
                flips+=int(selected)
            if not fixed and len(live)==1:
                private[(live[0],m%wheel)].append(j)
                continue
            if not fixed and len(live)>1:
                shared.append((j,[(i,m%wheel) for i in live]))
                continue
            value=1 if not fixed or count[j]%2==0 else -1
            if changed and selected:
                value=-value
            signs[j]=value
            for i in live:
                forced[(i,m%wheel)]+=value
        for j,live in shared:
            value=-1 if sum(forced[cell] for cell in live)>0 else 1
            signs[j]=value
            for cell in live:
                forced[cell]+=value
        for cell in cells:
            data=private[cell]
            needed=-forced[cell]
            assert abs(needed)<=len(data), (cell,needed,len(data))
            positives=(len(data)+needed)//2
            for pos,j in enumerate(data):
                signs[j]=1 if pos<positives else -1
        measured={}
        for i,(d,h) in enumerate(forms):
            for b in range(wheel):
                measured[i,b]=sum(signs[m-lo] for m in range(lo+((b-lo)%wheel),hi+1,wheel)
                                  if mask[d*d*m-h])
        assert all(abs(n)<=1 for n in measured.values())
        for j,sgn in enumerate(signs):
            assert (sgn==0)==bool(square[j])
            if not square[j] and count[j]<=2:
                m=lo+j
                target=(-1)**count[j]
                if changed and count[j]==2 and mask[m-6] and (m-6)%150==47:
                    target=-target
                assert sgn==target
        variations.append(measured)
    assert variations[0]==variations[1] and flips>0
    print("m range",lo,hi,"forms",forms,"residue modulus",wheel)
    print("prescribed squarefree integers with <=2 factors",protected)
    print("selected actual center semiprimes with m-6 prime",flips)
    print("all 25 square-layer cell sums identical, absolute maximum",max(map(abs,variations[0].values())))


if __name__=="__main__":
    verify()
