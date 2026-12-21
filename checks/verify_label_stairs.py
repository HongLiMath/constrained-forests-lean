"""Finite exact check of the successive price thresholds.

A deliberately exponential small-instance substitute for the metric test
arXiv:2612.22839, Lemma 42(a).  It finds an eligible endpoint tree by trying
all vertex supersets. It has a *stronger* negative certificate than needed.
The preprint’s polynomial metric test is not implemented or verified here.
"""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from random import Random
from argparse import ArgumentParser
from port_growth import Growth, Edge, Trial, bits, parts, at
from verify_premium import random_trial, long_chain, tripod

class LabelRun:
    def __init__(self,g):
        self.g=g
        z=self.z=g.q
        n=self.z.n
        self.dead=[F(0) for _ in range(n)]
        for f in g.frames:
            for v in range(n):
                if self.dead[v]==f.left and f.at[v] in f.active:
                    self.dead[v]+=f.dt
        order=sorted(range(len(z.edges)),key=lambda i:z.edges[i].c)
        trees={}
        for S in range(1,z.V+1):
            U={v:1<<v for v in bits(S)}
            T=[]
            for i in order:
                e=z.edges[i]
                if e.u not in U or e.v not in U: continue
                a,b=U[e.u],U[e.v]
                if a!=b:
                    T.append(i)
                    for v in bits(a|b):
                        U[v]=a|b
            if len(T)+1==len(U):
                trees[S]=(z.cost(T),tuple(T))
        self.trees=trees
        @lru_cache(None)
        def optimum(mask):
            if not mask:return {0:F(0)}
            table={}
            S=mask
            while S:
                if S&(mask&-mask) and not z.need(S) and S in trees:
                    for j,price in optimum(mask^S).items():
                        count=j+int(bool(S&z.P))
                        value=price+trees[S][0]
                        table[count]=min(value,table.get(count,value))
                S=(S-1)&mask
            return table
        self.opt=optimum(z.V)
        self.loss={j:sum((f.dt*min(len(f.active),j) for f in g.frames),F(0))
                   for j in self.opt}
        assert self.opt and all(j>0 and g.Y<=C for j,C in self.opt.items())
        self.cache={}
    def labels(self,B):
        key=frozenset(B)
        if key not in self.cache:
            z,g=self.z,self.g
            tag=[F(0) for _ in range(z.n)]
            total=F(0)
            for f in g.frames:
                groups=parts(z.n,z.edges,B,f.cells)
                count=0
                for A in groups:
                    if not any(X&A for X in f.active):
                        continue
                    v=max(bits(A),key=lambda w:(self.dead[w],-w))
                    assert self.dead[v]>=f.left+f.dt and tag[v]==f.left
                    tag[v]+=f.dt
                    count+=1
                assert count
                total+=f.dt*count
            assert total==sum(tag)
            self.cache[key]=total,tuple(tag)
        return self.cache[key]
    def candidates(self,B,stats):
        key=('trees',frozenset(B))
        if key in self.cache:
            return self.cache[key]
        z,g=self.z,self.g
        S,h=self.labels(B)
        possibilities=[]
        for X,(price,T) in self.trees.items():
            labels=[h[v] for v in bits(X) if h[v]]
            if len(labels)<2:continue
            W=sum(labels)-max(labels)
            nS,nh=self.labels(B|set(T))
            assert S-nS>=W>0
            assert sum(1 for r in nh if r)<sum(1 for r in h if r)
            stats['endpoint_trees']+=1
            if price:
                stats['positive_tag_capacity']+=int(price<2*W)
            possibilities.append((price/W,price,X,T))
        self.cache[key]=possibilities
        return possibilities
    def run(self,t,steps,xi,stats,mode=0):
        g,z=self.g,self.z
        B=set()
        S,_=self.labels(B)
        assert S==g.Y
        gains=[]
        certs=[]
        spacing=t/steps
        prices=[2-t+i*spacing for i in range(steps)]
        for a in prices:
            assert 1<a<2 and 0<xi<(a-1)/4
            while True:
                poss=self.candidates(B,stats)
                choices=[v for v in poss if v[0]<=a]
                if not choices:
                    for j,C in self.opt.items():
                        assert S<=C/(a-4*xi)+self.loss[j]
                        stats['failed_test_bounds']+=1
                    break
                _,price,X,T=(min(choices) if mode==0 else max(choices))
                old=B
                B=B|set(T)
                after,_=self.labels(B)
                assert z.cost(B-old)<=price<=a*(S-after)
                stats['accepted_steps']+=1
                S=after
            gains.append(g.Y-S)
            certs.append(1/(a-4*xi))
        F0,actual=g.reverse(bought=B)
        assert all(not z.need(A) for A in parts(z.n,z.edges,F0))
        assert S==actual
        ALG=z.cost(F0)
        plain=z.cost(g.reverse()[0])
        assert plain<=2*g.Y-2*g.D
        assert ALG<=2*S-2*g.D+z.cost(B)
        assert 2*(g.Y-S)-z.cost(B)>=spacing*sum(gains)
        # Finite lower sum for log(2/(2-t)) suffices for the test.
        log_lower=sum(spacing/(a+spacing) for a in prices)
        nu=4*spacing+8*xi
        assert spacing*sum(certs)<=log_lower+nu
        for j,C in self.opt.items():
            bound=2*g.Y-2*g.D-max(0,t*(g.Y-self.loss[j])-(log_lower+nu)*C)
            assert min(ALG,plain)<=bound
            stats['final_comparisons']+=1
        stats['runs']+=1
        stats['strict_improvements']+=int(ALG<plain)
        stats['at_least_two_rounds']+=int(len({x for x in gains if x>0})>=2)
        stats['max_labels']=max(stats['max_labels'],len([x for x in self.dead if x]))
        return min(ALG,plain)

def specialized(num):
    # Disjoint star-like improvements at distinct price thresholds.
    z=num
    costs=[F(1),F(11,10),F(5,4),F(13,10)]
    edges=[]
    for s in range(z):
        i=4*s
        w=costs[s]
        for v in range(3):
            edges.append(Edge(i+v,i+3,w,1))
            edges.append(Edge(i+v,i+(v+1)%3,w*F(19-3*(s%2),10),1))
        if i:
            edges.append(Edge(i-1,i+3,80,2))
    def need(M):
        return any(((M>>(4*j))&7) not in (0,7) for j in range(z))
    return Trial(4*z,edges,[],need,F(1,8),'planted')

def main(quick=False):
    r=Random(8980143)
    stats=Counter()
    cases=[random_trial(r,j) for j in range(16 if quick else 145)]
    cases+=[tripod(3),long_chain(4,9,False),specialized(1),specialized(2)]
    for z in cases:
        g=Growth(z)
        ex=LabelRun(g)
        for it in range(3):
            bought={i for i in range(len(z.edges)) if r.random()<.22}
            prev,_=ex.labels(bought)
            sol,S=g.reverse(bought=bought)
            assert S==prev and z.cost(sol)<=2*S-2*g.D+z.cost(bought)
            stats['arbitrary_purchases']+=1
        for m,t in enumerate([F(1,2),F(9,10)]):
            ex.run(t,32,F(1,1000),stats,mode=m)
    for d in (2,4):
        t=F(9999,10000) if d==2 else F(1,2)
        u=t/(4-t)
        assert u<=F(1,3)
        hi=2*sum(u**(2*i+1)/(2*i+1) for i in range(10))
        hi+=2*u**21/(21*(1-u*u))
        rho=2-t+hi+F(1,100000)
        assert rho<(F(169316,100000) if d==2 else F(178770,100000))
        print('certified_upper_j',d,float(rho))
    for k,v in sorted(stats.items()):print(f'{k}={v}')
    return stats

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--quick',action='store_true')
    main(p.parse_args().quick)

