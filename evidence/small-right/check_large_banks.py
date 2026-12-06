# Export edition. Inputs are sibling data files. The original result tables are read-only.
import math,struct,sqlite3,zlib,hashlib,json,sys
from pathlib import Path
from cypari import pari
import csv
folder=Path(__file__).resolve().parent/'banks'
B=set(range(4,1050,6))
for k in (41588,309661):
 bt=(folder/f'fixed-{k}.json').read_bytes()
 sh=hashlib.sha256(bt).hexdigest()
 mx=max(pair[0] for pair in json.loads(bt)[1].values())
 kk,meta,assign=json.loads(bt);assert kk==k and {b for b,a in assign}==B and len(assign)==175
 for akey,(last,dh) in meta.items():
  a=int(akey)
  with (folder/f'rights-{k}-{a}.csv').open(encoding='utf8',newline='') as file:
   lines=csv.reader(file);next(lines)
   raw=b''.join(struct.pack('<QQQ', *map(int, row)) for row in lines)
  assert len(raw)==24*k and hashlib.sha256(raw).hexdigest()==dh
  assert struct.unpack_from('<Q',raw,len(raw)-24)[0]==last
  prev=0
  for q,f0,g0 in struct.iter_unpack('<QQQ',raw):
   assert q%1050==a and prev<q and q>2*k and pari(q).isprime() and pari(q+6).isprime();prev=q
   for n,f in ((q+2,f0),(q+8,g0)):
    v,r=divmod(n,f);assert r==0 and pari(f).isprime() and (v==1 or pari(v).isprime())
   if k==41588:
    s=pari(q-2).factor();assert all(int(s[i,0])<=7 or int(s[i,0])>2*k for i in range(s.nrows()))
   else:
    z,f=(q+8,g0) if a%5==2 else (q+2,f0)
    assert (f>2*k or f<=7) and (z//f<=7 or z//f>2*k)
  assert prev==last
 assert mx==max(t[0] for t in meta.values()) and all(math.gcd((b-a)*(b-a+2),210)==1 for b,a in assign)
 print('LARGE_BANK_READBACK',k,len(B),k*len(meta),mx,sh,flush=True)
