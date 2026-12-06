# Export edition. Inputs are sibling data files. The original result tables are read-only.
import math,itertools,json,sqlite3,hashlib,zlib
from fractions import Fraction
from pathlib import Path
K=54
raw=(Path(__file__).resolve().parent/'banks/fixed-54.json').read_bytes()
sha=hashlib.sha256(raw).hexdigest()
maxq=129587
k,proof,rows,groups=json.loads(raw);assert k==K and len(rows)==175 and len(proof)==189 and maxq==129587
def factors(x):
 f=[];p=2
 while p*p<=x:
  while not x%p:f.append(p);x//=p
  p+=1 if p==2 else 2
 if x>1:f.append(x)
 return f
def real(q):return factors(q)==[q] and factors(q+6)==[q+6] and 1<=len(factors(q+2))<=2 and 1<=len(factors(q+8))<=2
bank=set()
for q,f,g in proof:
 assert real(q) and factors(q+2)==[p for p,e in f for _ in range(e)] and factors(q+8)==[p for p,e in g for _ in range(e)];bank.add(q)
assert len(bank)==189 and max(bank)==maxq
ps=[p for p in range(11,109) if factors(p)==[p]]
for b,qs,rs in rows:
 assert b%6==4 and len(set(qs))==K and set(qs)<=bank and all(math.gcd((b-q)*(b-q+2),210)==1 for q in qs)
 assert set(map(int,rs))==set(ps) and all((r-q)*(r-q+2)%int(p) for p,r in rs.items() for q in qs)
assert {r[0] for r in rows}==set(range(4,1050,6))
pool=[q for q in range(5,maxq,6) if (q%5==2 or q==5) and q%7 in (3,5) and real(q)];assert len(pool)==56
checks=[]
for p in (11,23):
 feasible=[(r,[q for q in pool if (r-q)*(r-q+2)%p==0]) for r in range(p) if sum((r-q)*(r-q+2)%p==0 for q in pool)<=2]
 checks.append(feasible)
assert checks[0]==[(3,[5,47])] and all(any(y not in (5,47) for y in t) for _,t in checks[1])
for omissions in itertools.combinations(pool,2):
 vv=[s for s in pool if s not in omissions];assert any(len({(q+e)%p for q in vv for e in (0,-2)})==p for p in (11,23))
th=Fraction(4998,10000);M=Fraction(400238,100000);assert th*M/2>1 and 108*Fraction(1,10**7)<Fraction(4999,10000)-th
print('FINAL_MASTER_AUDIT',sha,len(bank),max(bank),len(rows),len(pool),checks,str(th*M/2),flush=True)
