# Adapted for stand-alone replay. The last output line is canonical JSON.
import json,sqlite3,zlib,hashlib,subprocess,pathlib
from fractions import Fraction
root=pathlib.Path(__file__).resolve().parents[2]/'goldbach-chen-39ed'
def enclose(params,js,steps=131072):
 full=(root/'fast-sol'/'chen39_wu_short_margin.cjs').read_text(encoding='utf-8')
 src=full.split('const options = process.argv.slice(2);')[0]
 src=src.replace('65_536;',str(steps)+';').replace('32_768;',str(steps)+';')
 src=src.replace('6 * grid','10 * grid').replace('6n * scale','10n * scale')
 data=subprocess.run(['node','-e',src+js,json.dumps(params,separators=(',',':'))],cwd=root,capture_output=True,encoding='utf-8')
 if data.returncode:raise RuntimeError(data.stderr)
 return json.loads(data.stdout)
import math,itertools,functools,sys
from fractions import Fraction
import numpy as np

def residual(k,v,s1,s2,split,caps,M=2048,exact=False):
 k,v,s1,s2=map(lambda x:Fraction(str(x)),(k,v,s1,s2))
 split=[Fraction(str(q)) for q in split];caps=[Fraction(str(q)) for q in caps]
 soft=[v]+sorted(set(t for t in caps if v<t<s2))+[s2]
 edges=[k]+split+[v]+soft[1:]+[s1,Fraction(1)];ranges=list(zip(edges,edges[1:]))
 cs=len(split)+1;ce=len(ranges)-2;nr=len(ranges)
 assert all(l<h for l,h in ranges) and len(caps)==cs
 den0=math.lcm(*(t.denominator for t in edges))
 los=[int(l*den0) for l,h in ranges];his=[int(h*den0) for l,h in ranges]
 acc=[[int(ranges[t][1]<=u) for t in range(cs,ce)] for u in caps]
 scale=2**40;lim=2**20;bins=[]
 for l,h in ranges:
  lo=math.floor(l*M);hi=math.ceil(h*M)
  if exact:
   ar=np.array([(scale+i-1)//i for i in range(lo,hi)],dtype=np.int64)
  else:
   ar=1/(np.arange(lo,hi,dtype=float)+.5)
  bins.append((lo,ar))
 @functools.lru_cache(None)
 def poly(ids):
  if not ids:return 0,np.array([scale if exact else 1.],dtype=np.int64 if exact else float)
  l,a=poly(ids[:-1]);r,b=bins[ids[-1]];last=M-l-r
  if last<=0:return M,np.array([0],dtype=a.dtype)
  if not exact:return l+r,np.convolve(a,b)[:last]
  ah=a//lim;bh=b//lim;al=a%lim;bl=b%lim
  assert min(len(a),len(b))*max(int(ah.max()),int(al.max()))*max(int(bh.max()),int(bl.max()))<2**60
  hh=np.convolve(ah,bh)[:last];ll=np.convolve(al,bl)[:last]
  mix=np.convolve(ah,bl)[:last]+np.convolve(al,bh)[:last]
  return l+r,hh+(mix+ll//lim)//lim+1
 total=Fraction(0) if exact else 0.;terms=0
 def count(ids,last,zl,zh):
  nonlocal total,terms
  if zl>den0:return
  j=len(ids)
  if zh>=den0 and j>=5:
   cnt=tuple(ids.count(i) for i in range(nr))
   sm=sum(cnt[:cs]);med=sum(cnt[cs:ce]);c=cnt[ce]
   if sm>=3 and med>=2:
    g=2-sm-2*med-c+sum(cnt[i]*cnt[t]*acc[i][t-cs] for i in range(cs) for t in range(cs,ce))
    if g>0:
     l,ar=poly(ids[:-1]);v0,v1=ranges[last];dim=j-1
     if exact:
      beg=max(l,math.ceil(M*(1-v1))-dim);end=min(l+len(ar)-1,math.floor(M*(1-v0)))
     else:
      beg=max(l,math.ceil(M*(1-v1)-dim/2));end=min(l+len(ar)-1,math.floor(M*(1-v0)-dim/2))
     if beg<=end:
      d=np.arange(beg,end+1,dtype=np.int64)
      if exact:
       den=np.maximum(math.floor(M*v0),M-d-dim);num=ar[beg-l:end-l+1]*M
       assert (int(ar.max())*M+M)*len(ar)<2**62
       mass=Fraction(int(((num+den-1)//den).sum()),scale)
      else:mass=(ar[beg-l:end-l+1]*M/(M-d-dim/2)).sum()
      total+=mass*g/math.prod(math.factorial(vv) for vv in cnt);terms+=1
  for i in range(last,nr):
   if zl+los[i]>den0:break
   if i>=cs and sum(y<cs for y in ids)<3:break
   if i>=ce and sum(cs<=y<ce for y in ids)<2:break
   count(ids+(i,),i,zl+los[i],zh+his[i])
 count((),0,0,0)
 return total,terms

JSCODE="let args = JSON.parse(process.argv[1]);\nconst theta0=args.theta, a0=args.a, k0=args.k, v0=args.v, s10=args.s1, s20=args.s2;\nconst cuts=[k0,...args.split,v0], caps=args.caps;\nconst R=n=>rational(n,1_000_000);\nconst b3=R(args.b3),a=R(a0),k=R(k0),v=R(v0),s1=R(s10),s2=R(s20);\nassert(0<k0 && k0<v0 && v0<s20 && s20<s10 && 3*s10<1_000_000);\nassert(3*s10+k0>1_000_000 && 2*s10+s20+v0>1_000_000 && 4*s20>1_000_000);\nassert(a0-s10>2*k0 && 3*(theta0-2*a0)>1_000_000-theta0);\nassert(2*(theta0-2*args.b3)>1_000_000-theta0 && 5*(theta0-2*args.b6)>1_000_000-theta0);\nassert(5*k0>6*(1000000-theta0) && 3*v0+2*s20<1000000);\n\nassert(k0+theta0>1000000 && a0<10*k0);\nlet G={};\nG.zero=div(f(div(a,k)),k);\nG.one=integral(t=>div(F(div(sub(a,t),t)),mul(t,t)),k,v);\nfunction labelled(hi){return integral(t=>div(F(div(sub(a,t),k)),mul(k,t)),k,hi);}\nG.small=labelled(v);G.to1=labelled(s1);G.to2=labelled(s2);\nfunction triple(t,l){\n return div(log(div(sub(sub(one,t),l),l)),mul(t,sub(one,t)));\n}\nG.seven=integral(t=>triple(t,t),s1,rational(1,3));\nG.eight=integral(t=>triple(t,t),s2,rational(1,3));\nG.nine=integral(t=>triple(t,s1),k,s1);\nG.ten=integral(t=>triple(t,s2),v,s2);\nG.pairs=rational(0);\nfor(let j=0;j<caps.length;j++){\n const l=cuts[j],h=cuts[j+1],w=caps[j];\n assert(l<h && v0<w && w<=s20);\n const upper=Math.min(h+w,a0-2*k0);\n const pts=[...new Set([l+v0,h+v0,l+w,h+w,upper])].filter(x=>x<=upper).sort((x,y)=>x-y);\n for(let i=1;i<pts.length;i++){\n  const x0=pts[i-1],x1=pts[i],mid=(x0+x1)/2;\n  if(x0<l+v0 || mid>=h+w)continue;\n  const inc=integral(t=>{\n   const low=mid>=l+w?sub(t,R(w)):R(l);\n   const high=mid<=h+v0?sub(t,R(v0)):R(h);\n   const ratio=add(log(div(high,low)),log(div(sub(t,low),sub(t,high))));\n   return mul(div(f(div(sub(a,t),k)),mul(k,t)),ratio);\n  },R(x0),R(x1));\n  G.pairs=add(G.pairs,inc);\n }\n}\nlet gross=add(mul(rational(4),G.zero),add(G.small,G.pairs));\nlet costs=add(mul(two,G.one),add(G.to1,G.to2));\nconst switch3=mul(div(two,b3),add(mul(two,add(G.seven,G.eight)),add(G.nine,G.ten)));\nconst pre=div(sub(gross,add(costs,switch3)),rational(4));\nconsole.log(JSON.stringify({forwardAndThree:formatBound(pre),components:Object.fromEntries(Object.entries(G).map(([key,val])=>[key,formatBound(val)]))}));\n"
PA={"theta":952320,"a":468200,"k":62500,"v":118500,"s1":332000,"s2":262000,"split":[95500],"caps":[261500,229000],"b3":464230,"b6":471380}
def certify(pa,M=8192,steps=131072):
 val=enclose(pa,JSCODE,steps)
 k,v,s1,s2=(Fraction(pa[t],1000000) for t in ('k','v','s1','s2'))
 split,caps=([Fraction(j,1000000) for j in pa[t]] for t in ('split','caps'))
 vol,n=residual(k,v,s1,s2,split,caps,M,True)
 finish=Fraction(val['forwardAndThree'][0])-vol/Fraction(2*pa['b6'],1000000)
 return {'pars':pa,'sieve':val,'mesh':M,'steps':steps,'volumeUpper':str(vol),'shapes':n,'marginLower':str(finish)}
if __name__=='__main__':
 ans=certify(PA)
 print(ans['sieve']['forwardAndThree'],float(Fraction(ans['volumeUpper'])),float(Fraction(ans['marginLower'])),ans['shapes'],flush=True)
 assert Fraction(ans['marginLower'])>0
 enc=json.dumps(ans,sort_keys=True,separators=(',',':')).encode()
 print(enc.decode())
