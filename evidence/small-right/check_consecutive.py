# Export edition. Inputs are sibling data files. The original result tables are read-only.
import sqlite3,hashlib,math,json,zlib,sys,pathlib,struct
from functools import lru_cache
import csv
from flint import fmpz
from cypari import pari
pari.allocatemem(24<<20,160<<20)
def audit(e,span,m):
 folder=pathlib.Path(__file__).resolve().parent/'tables'
 with (folder/'consecutive_right_high.csv').open(encoding='utf8',newline='') as f:
  htab={int(r['i']):(int(r['s']),r['sha']) for r in csv.DictReader(f) if int(r['e'])==e}
 with (folder/'consecutive_right_hits.csv').open(encoding='utf8',newline='') as f:
  rows=sorted((int(r['j']),int(r['i']),int(r['q'])) for r in csv.DictReader(f)
              if int(r['e'])==e and int(r['j'])<span)
 base=3*(1<<(e-1));tab={};prev={};ds=hashlib.sha256();cnt=[0]*span
 qmax=max(q for j,i,q in rows)
 primes=[]
 for u in range(2,math.isqrt(qmax+8)+1):
  if all(u%t for t in primes if t*t<=u):primes.append(u)
 @lru_cache(None)
 def fs(q):
  n=q;li=[]
  for b in primes:
   if b*b>n:break
   while n%b==0:n//=b;li.append(b)
  if n>1:li.append(n)
  assert math.prod(li)==q
  return li
 for j,i,q in rows:
  assert 0<=j<span and i>prev.get(j,-1)
  prev[j]=i
  n=base+4+6*j;p=n-q
  assert 2<q<p and p==base-1-6*i and q==5+6*(i+j)
  assert len(fs(q))==len(fs(q+6))==1 and 1<=len(fs(q+2))<=2 and 1<=len(fs(q+8))<=2
  if i not in tab:
   s,sha=htab[i]
   assert s==1 or (s<=1024 and len(fs(s))==1)
   v,r=divmod(p+2,s);assert r==0
   for z in (v,p):
    assert pari(z).isprime()==1 and fmpz(z).is_prime()==1
   assert hashlib.sha256(json.dumps([e,i,str(p),s,str(v)],separators=(',',':')).encode()).hexdigest()==sha
   tab[i]=s
  cnt[j]+=1;ds.update(struct.pack('>IQQI',j,i,q,tab[i]))
 assert all(t==m for t in cnt)
 rec={'e':e,'targets':span,'witnesses':len(rows),'distinctHigh':len(tab),'distinctRight':len({r[2] for r in rows}),'qmax':qmax,
      'span':[4,4+6*(span-1)],'rowCycle':175,'minimumKept':min(cnt),'maximumKept':max(cnt),'sha':ds.hexdigest()}
 data=json.dumps(rec,sort_keys=True,separators=(',',':')).encode()
 print(json.dumps(rec),flush=True)
if __name__=='__main__':audit(*map(int,sys.argv[1:4]))
