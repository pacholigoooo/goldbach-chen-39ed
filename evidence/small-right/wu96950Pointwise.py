# Adapted for stand-alone replay. The last output line is canonical JSON.
import json,subprocess,pathlib,re,sys,sqlite3,zlib,hashlib
proj=pathlib.Path(__file__).resolve().parents[2]/'goldbach-chen-39ed'
def basebound(th,a,k,k2,s1,s2,lam,steps=131072):
    src=(proj/'CheckChen39FixedRightWuRetuning.cjs').read_text(encoding='utf-8')
    def subs(old,new):
        nonlocal src
        assert old in src,old
        src=src.replace(old,new)
    subs('const trimmed = process.argv.includes("--trimmed");','const trimmed = true;')
    for before,num in [('97018',th),('47016',a)]:
        subs('rational('+before+', 100_000)',f'rational({num}, 1_000_000)')
    for before,num in [('74563',k),('113527',k2),('317201',s1),('267085',s2),('316260',lam)]:
        subs(before+', 1_000_000)',str(num)+', 1_000_000)')
    subs('averaged ? 252 : 247','averaged ? 252 : 260')
    subs('199n / 50n','7n / 2n')
    subs('rational(199, 50)','rational(7, 2)')
    subs('assert(sub(wuCofactorLimit, sub(one, kappa))[0] > 0n);','assert(sub(wuCofactorLimit, rational(12,13))[0] > 0n); assert(sub(kappa,rational(1,14))[0] > 0n);')
    subs('131_072;',str(steps)+';')
    subs('eval(source);','source=source.replace("assert(margin[0] > 0n);","");\neval(source);')
    p=subprocess.run(['node','-e',src],cwd=proj,text=True,encoding='utf-8',capture_output=True)
    if p.returncode:raise RuntimeError(p.stderr)
    data=json.loads(p.stdout[p.stdout.index('{'):])
    return data,p.stdout.splitlines()[0]
import math,itertools,functools,sys
from fractions import Fraction
import numpy as np

def rebate(k,k2,s1,s2,lam,M=2048,scale=2**26,detail=False):
    k,k2,s1,s2,lam=map(lambda x:Fraction(str(x)),(k,k2,s1,s2,lam))
    ranges=((k,k2),(k2,lam-k2),(lam-k2,lam-k),(lam-k,s2),(s2,s1),(s1,Fraction(1)))
    assert all(l<h for l,h in ranges)
    bins=[]
    for l,h in ranges:
        lo=math.ceil(M*l); hi=math.floor(M*h)
        assert hi>lo
        bins.append((lo,np.array([scale//(i+1) for i in range(lo,hi)],dtype=np.int64)))
    @functools.lru_cache(None)
    def poly(indices):
        if not indices:return 0,np.array([scale],dtype=np.int64)
        l,a=poly(indices[:-1]);r,b=bins[indices[-1]]
        if l+r>=M:return M,np.zeros(1,dtype=np.int64)
        assert int(a.sum())*int(b.sum())<2**62
        return l+r,np.convolve(a,b)[:M-l-r]//scale
    total=Fraction(0); saved=[]
    def shapes(tup,start,sum_l):
        j=len(tup)
        for idx in range(start,6):
            low=sum_l+ranges[idx][0]
            if low>=1:break
            nv=tup+(idx,)
            if idx<5 or low+ranges[5][0]<1:
                yield from shapes(nv,idx,low)
            if j+1<5 or nv[:3]!=(0,0,0):continue
            counts=tuple(nv.count(i) for i in range(6))
            s,m,part,b,c,h=counts
            z=min((math.comb(s-2,2) if s>=4 else 0)+(s-2)*m,2*b+c)
            if not z:continue
            upper=sum(ranges[i][1] for i in nv)
            if upper<=1:continue
            yield nv,counts,z
    for ids,cnts,z in shapes((0,0),0,2*k):
        l,a=poly(ids[:-1])
        j1=len(ids)-1
        low,hi=ranges[ids[-1]]
        start=max(l,math.ceil(M*(1-hi)))
        stop=min(l+len(a)-1,math.floor(M*(1-low))-j1)
        if stop<start:continue
        d=np.arange(start,stop+1,dtype=np.int64)
        msum=int((a[start-l:stop-l+1]*M//(M-d)).sum())
        part=Fraction(z*msum,scale*math.prod(math.factorial(i) for i in cnts))
        if part:
            total+=part;saved.append((cnts,z,float(part)))
    if detail:return total,sorted(saved,key=lambda row:-row[-1]),poly.cache_info()
    return float(total)

def run():
 pars=(969500,469490,72000,116000,318700,265500,318800)
 data,buch=basebound(*pars)
 P=list(map(lambda v:Fraction(v,1000000),pars[2:]))
 val,rows,cache=rebate(*P,M=4096,detail=True)
 add=val/Fraction(2*pars[1],1000000)
 floor=Fraction(data['margin'][0])+add
 assert floor>Fraction(1,5000)
 print('old',data['margin'],'angular',str(val),'credit',float(add),'net_lower',float(floor),'cells',len(rows),flush=True)
 receipt={'parameters':pars,'base':data,'buchstab':buch,'angular':str(val),'credit':str(add),'floor':str(floor),'patterns':rows}
 print(json.dumps(receipt,sort_keys=True,separators=(",",":")))
run()
