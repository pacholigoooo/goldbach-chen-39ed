"""Certified cover of the actual ordered pairs of companion factor counts."""

import argparse
from collections import deque
from fractions import Fraction as Q

from JointHighCompanions import angular,companion_bounds


def min_cut(nodes,edges):
    graph=[[] for _ in range(nodes)]
    for v,w,cap in edges:
        back=len(graph[w]);forward=len(graph[v])
        graph[v].append([w,back,cap])
        graph[w].append([v,forward,0])
    while True:
        depth=[-1]*nodes
        depth[0]=0
        queue=deque([0])
        while queue:
            v=queue.popleft()
            for w,_,capacity in graph[v]:
                if capacity and depth[w]<0:
                    depth[w]=depth[v]+1
                    queue.append(w)
        if depth[1]<0:
            return [d>=0 for d in depth]
        current=[0]*nodes
        def push(v,wanted):
            if v==1:
                return wanted
            while current[v]<len(graph[v]):
                e=graph[v][current[v]]
                w,back,capacity=e
                if capacity and depth[w]==depth[v]+1:
                    sent=push(w,min(wanted,capacity))
                    if sent:
                        e[2]-=sent
                        graph[w][back][2]+=sent
                        return sent
                current[v]+=1
            return 0
        while push(0,sum(e[2] for e in graph[0])):
            pass


def optimized_cover(a,c,Y,cap,target,mode,mesh=2000,split=None,table=False):
    def bad(r,s):
        if mode=='sum':
            return r+s>target
        if mode=='corner':
            return min(r,s)>target or (r,s)==(cap,target)
        return min(r,s)>target
    left_orders=[r for r in range(1,cap+1) if any(bad(r,s) for s in range(1,cap+1))]
    right_orders=[s for s in range(1,cap+1) if any(bad(r,s) for r in range(1,cap+1))]
    step=Q(1,mesh)
    mass={r:angular(c,Y,r,r,step) for r in set(left_orders+right_orders)}
    base=companion_bounds(a,c,Y,cap,step,True,split,False)
    C=[min(base[:i+1]) for i in range(cap+2)]
    ids={}
    edges=[]
    scale=10**14
    for side,orders in enumerate((left_orders,right_orders)):
        for r in orders:
            for i in range(r+1):
                for j in range(cap+1):
                    v=ids[side,r,i,j]=2+len(ids)
                    weight=(scale*mass[r][i]*(C[j]-C[j+1])).__ceil__()
                    edges.append((0,v,weight) if side==0 else (v,1,weight))
    infinite=1+sum(weight for _,_,weight in edges)
    for (side,r,i,j),v in ids.items():
        if j<cap:
            w=ids[side,r,i,j+1]
            edges.append((w,v,infinite) if side==0 else (v,w,infinite))
    for r in left_orders:
        for s in right_orders:
            if bad(r,s):
                for i in range(r+1):
                    for j in range(s+1):
                        edges.append((ids[0,r,i,j],ids[1,s,j,i],infinite))
    reach=min_cut(len(ids)+2,edges)
    thresholds=[]
    cost=Q(0)
    for side,orders in enumerate((left_orders,right_orders)):
        chosen={}
        for r in orders:
            for i in range(r+1):
                sel=[j for j in range(cap+1) if reach[ids[side,r,i,j]]==bool(side)]
                h=sel[0] if sel else cap+1
                assert sel==list(range(h,cap+1))
                chosen[r,i]=h
                cost+=mass[r][i]*C[h]
        thresholds.append(chosen)
    # The upper certificate depends only on this finite incidence check.
    for r in left_orders:
        for s in right_orders:
            if bad(r,s):
                for i in range(r+1):
                    for j in range(s+1):
                        assert thresholds[0][r,i]<=j or thresholds[1][s,j]<=i
    if table:
        for side,orders in enumerate((left_orders,right_orders)):
            for r in orders:
                print('side order thresholds',side,r,[thresholds[side][r,i] for i in range(r+1)])
    return cost


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for s in ('a','c','Y'):
        cli.add_argument('--'+s,type=Q,required=True)
    cli.add_argument('--cap',type=int,required=True)
    cli.add_argument('--target',type=int,required=True)
    cli.add_argument('--mode',choices=['sum','min','corner'],required=True)
    cli.add_argument('--split',type=Q)
    cli.add_argument('--mesh',type=int,default=2000)
    cli.add_argument('--table',action='store_true')
    cli.add_argument('--max-fee',type=Q)
    v=cli.parse_args()
    value=optimized_cover(v.a,v.c,v.Y,v.cap,v.target,v.mode,v.mesh,v.split,v.table)
    print('verified cover upper numerator over 10^12',(value*10**12).__ceil__(),float(value),flush=True)
    if v.max_fee is not None:
        assert value<v.max_fee
