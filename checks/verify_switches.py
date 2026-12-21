"""Structural property tests for the two reattachment procedures.

No geometric assumptions or numerical gaps are used in this script.  It
randomizes the actual endpoints of representatives, the nested blocks and
their paths. The hypotheses enforced here are the laminarity, disjoint
sources, two exterior hits and intact-subblock conditions from the proof.
It verifies the resulting partitions, not the probability of a good block.
"""
from collections import Counter,defaultdict
from itertools import combinations
from random import Random
from argparse import ArgumentParser

def side(T,A,e,start):
    adj=defaultdict(list)
    for i,(a,b) in T.items():
        if i!=e and a in A and b in A:
            adj[a].append(b)
            adj[b].append(a)
    stack=[start]
    S={start}
    while stack:
        for b in adj[stack.pop()]:
            if b not in S:
                stack.append(b)
                S.add(b)
    return frozenset(S)

def components(A,edges):
    groups={a:frozenset([a]) for a in A}
    for e in edges:
        a,b=e
        if a in A and b in A:
            if groups[a]!=groups[b]:
                u=groups[a]|groups[b]
                for x in u:
                    groups[x]=u
    return frozenset(groups.values())

def cut(ab,X):
    return (ab[0] in X)!=(ab[1] in X)

class SwitchTest:
    def __init__(self,n,r,mode):
        self.r=r
        self.nodes={}
        self.T={}
        self.depth={}
        self.n=n
        self.mode=mode
        self.V=frozenset(range(n))
        def build(a,b,d):
            A=frozenset(range(a,b))
            if a+1<b:
                j=(a+b)//2 if mode==0 else r.randrange(a+1,b)
                L=build(a,j,d+1)
                R=build(j,b,d+1)
                self.nodes[j]=(L,R)
                self.depth[j]=d
                self.T[j]=(j-1,j) if mode!=2 else (r.choice(sorted(L)),r.choice(sorted(R)))
            return A
        build(0,n,0)
        self.regions=[]
        for u,(l,v) in self.nodes.items():
            A=l|v
            ext=[j for j,e in self.T.items() if cut(e,A)]
            if len(ext)==2:
                self.regions.append((u,A,tuple(ext)))
        self.A={}
        self.groups={}
        self.cuts={}
        self.ends={}
        self.owners=defaultdict(list)
    def endpoint(self,i,A):
        return next(x for x in self.T[i] if x in A)
    def opposite(self,i,A):
        L,R=self.nodes[i]
        assert (A<=L) != (A<=R)
        return R if A<=L else L
    def prepare(self,dense=False):
        r=self.r
        order=self.regions[:]
        r.shuffle(order)
        if dense:
            order.sort(key=lambda x:-len(x[1]))
        for a,A,g in order:
            if not dense and r.random()<0.12:
                continue
            if any((A<=B or B<=A) and set(g)&set(self.groups[b]) for b,B in self.A.items()):
                continue
            smaller=[B for B in self.A.values() if B<A]
            if any(B>A and any(set(self.T[i])<=A for i in self.cuts[b]) for b,B in self.A.items()):
                continue
            i,j=g
            u,v=self.endpoint(i,A),self.endpoint(j,A)
            if u==v or (not dense and r.random()<.25):
                # Allow both original attachments to be in a single tip.
                v=r.choice(sorted(A-{u}))
            path=[]
            for e,xy in self.T.items():
                if not set(xy)<=A or any(set(xy)<=B for B in smaller):
                    continue
                X=side(self.T,A,e,u)
                if v not in X:
                    path.append((len(X),e,X))
            if not path:
                continue
            path.sort()
            sub=path if dense else [entry for entry in path if r.random()<.64]
            if not sub:
                sub=[r.choice(path)]
            l,h=sub[0][2],A-sub[-1][2]
            if not all(self.endpoint(t,A) in l|h for t in g):
                continue
            self.A[a]=A
            self.cuts[a]=tuple(e for _,e,_ in sub)
            self.ends[a]=l,h
            self.groups[a]=g
            self.owners[i].append(a)
            self.owners[j].append(a)
        for i,owners in self.owners.items():
            assert len(owners)<=2
            if len(owners)==2:
                U,V=(self.A[x] for x in owners)
                assert U.isdisjoint(V) and V<=self.opposite(i,U)
        for a,A in self.A.items():
            for b,B in self.A.items():
                if B<A:
                    assert not any(set(self.T[i])<=B for i in self.cuts[a])
                    assert all(set(self.T[i])<=A for i in self.groups[b])
        return self
    def nested_witness(self):
        """Two neighboring requests at each of three different splits.

        The parent swap may split off regions containing the lower swaps.
        All six requests satisfy the nested ownership and intactness tests.
        """
        assert self.n==32 and self.mode==0
        for a,A,g in self.regions:
            if a not in (12,20,11,13,19,21): continue
            v,w=min(A),max(A)
            assert set(g)=={v,w+1}
            self.A[a]=A
            self.groups[a]=g
            self.cuts[a]=tuple(sorted({v+1,w}))
            self.ends[a]=(frozenset([v]),frozenset([w]))
            for i in g:
                self.owners[i].append(a)
        assert len(self.A)==6
        for i in (16,12,20):
            assert len(self.owners[i])==2
        return self
    def other(self,i,a):
        return next(j for j in self.groups[a] if j!=i)
    def pick(self,S):
        return self.r.choice(sorted(S))
    def attach(self,i,a,tip):
        return (self.pick(self.ends[a][tip]),self.pick(self.opposite(i,self.A[a])))
    def top(self,s):
        r=self.r
        plans={}
        for a,A in self.A.items():
            if r.random()<.32:continue
            i,k=self.groups[a]
            if r.getrandbits(1):
                i,k=k,i
                s['top_reverse_orientation']+=1
            L=side(self.T,self.V,i,self.pick(self.opposite(i,A)))
            assert not L&A
            assert self.opposite(i,A)<=L
            assert not self.opposite(k,A)&L
            h={i:self.attach(i,a,0), k:self.attach(k,a,1)}
            plans[a]=(L,h,i,k)
        T1=dict(self.T)
        kept={}
        for a,(L,h,i,k) in plans.items():
            A=self.A[a]
            if any(set(h)&set(g) for b,(_,g,_,_) in plans.items() if b!=a):
                s['top_conflicts']+=1
                continue
            T1.update(h)
            for e in self.cuts[a]:
                X=side(self.T,A,e,h[i][0])
                if any(e in g or any(cut(x,A) or cut(x,L) or (set(x)<=A and cut(x,X))
                                    for x in g.values())
                       for b,(_,g,_,_) in plans.items() if b!=a):
                    s['top_cancelled_cut']+=1
                    continue
                assert e not in kept
                kept[e]=a,L,X,i
        assert len(components(self.V,T1.values()))==1 and len(T1)==self.n-1
        for e,(a,L,X,i) in kept.items():
            assert side(T1,self.A[a],e,T1[i][0])==X
            assert side(T1,self.V,i,T1[i][1])==L
            assert side(T1,self.V,e,T1[i][1])==L|X
            s['top_exact_cuts']+=1
        if kept:
            s['top_active']+=1
            s['top_max_simultaneous']=max(s['top_max_simultaneous'],len(kept))
            comps=components(self.V,[uv for x,uv in T1.items() if x not in kept])
            assert len(comps)==len(kept)+1
    def plans(self,forced=False):
        P={}
        for i,owners in self.owners.items():
            if forced:
                if i not in (16,12,20):continue
            elif self.r.random()>(0.78 if len(owners)==2 else .29):
                continue
            a=owners[0]
            j=self.other(i,a)
            if len(owners)==1:
                t=int(self.endpoint(j,self.A[a]) in self.ends[a][1])
                prim={i:self.attach(i,a,t)}
                extra=self.attach(i,a,1-t)
                data={a:t}
                use={i,j}
                fork=False
            else:
                b=owners[1]
                k=self.other(i,b)
                t=self.r.randrange(2)
                w=self.r.randrange(2)
                prim={i:(self.pick(self.ends[a][t]),self.pick(self.ends[b][w])),
                      j:self.attach(j,a,t),k:self.attach(k,b,w)}
                extra=(self.pick(self.ends[a][1-t]),self.pick(self.ends[b][1-w]))
                data={a:t,b:w}
                use={i,j,k}
                assert len(prim)==3
                fork=bool(self.r.getrandbits(1))
            P[i]=dict(prim=prim,extra=extra,data=data,use=use,fork=fork)
        return P
    def double(self,s,forced=False):
        P=self.plans(forced)
        T1=dict(self.T)
        retained={}
        done={}
        for i,p in P.items():
            if any(p['use']&q['use'] for j,q in P.items() if i!=j):
                s['double_conflicts']+=1
                continue
            T1.update(p['prim'])
            C={}
            for a,t in p['data'].items():
                A=self.A[a]
                for e in self.cuts[a]:
                    tip=self.pick(self.ends[a][1-t])
                    X=side(self.T,A,e,tip)
                    blocked=False
                    for j,q in P.items():
                        if i==j:continue
                        if e in q['use']:
                            blocked=True
                        for xy in list(q['prim'].values())+[q['extra']]:
                            if cut(xy,A) or (set(xy)<=A and cut(xy,X)):
                                blocked=True
                    if blocked:
                        s['double_cancelled_cut']+=1
                        continue
                    if not forced and self.r.random()<.19:
                        continue
                    assert e not in retained
                    retained[e]=i,a,X
                    C.setdefault(a,[]).append(e)
            if C:
                done[i]=p,C
        assert len(T1)==self.n-1 and len(components(self.V,T1.values()))==1
        if not done:return
        s['double_active']+=1
        s['double_max_simultaneous']=max(s['double_max_simultaneous'],len(done))
        if len(done)>1:
            s['double_simultaneous']+=1
            active=[a for i,(p,C) in done.items() for a in C]
            if any(self.A[a]<self.A[b] for a in active for b in active):
                s['double_nested']+=1
        for e,(i,a,X) in retained.items():
            assert side(T1,self.A[a],e,min(X))==X
            assert side(T1,self.V,e,min(X))==X
            for j,(p,C) in done.items():
                if i!=j:
                    assert not cut(p['extra'],X)
            s['double_exact_cuts']+=1
        current=dict(T1)
        links=[]
        for i in sorted(done,key=self.depth.get):
            p,C=done[i]
            extra=p['extra']
            start=components(self.V,list(current.values())+links)
            region=next(U for U in start if extra[0] in U)
            assert set(extra)<=region
            pieces=[]
            backs=[]
            for a,remove in C.items():
                A=self.A[a]
                assert A<=region
                term=self.ends[a][p['data'][a]]
                back=self.ends[a][1-p['data'][a]]
                assert {j for j,xy in current.items() if cut(xy,A)}==set(self.groups[a])
                assert not any(set(xy)&A for xy in links)
                before={j for j,xy in current.items() if set(xy)<=A}
                assert before=={j for j,xy in T1.items() if set(xy)<=A}
                for e in remove:
                    del current[e]
                slabs=components(A,current.values())
                rear=next(U for U in slabs if back<=U)
                front=next(U for U in slabs if term<=U)
                assert front!=rear
                mid=slabs-{front,rear}
                assert len(mid)==len(remove)-1
                pieces.extend(mid)
                s['middle_pieces']+=len(mid)
                backs.append(rear)
                assert rear&set(extra)
                # Every middle piece is exactly the interval of two original
                # cuts, so its zero test in the proof is still applicable.
                for M in mid:
                    boundary=[e for e in remove if cut(self.T[e],M)]
                    assert len(boundary)==2
                    before=components(A,[xy for j,xy in self.T.items() if j not in boundary])
                    assert M in before
                assert any(retained[e][2]==rear for e in remove)
            links.append(extra)
            if len(C)==2:
                if p['fork']:
                    links.append((p['prim'][i][0],extra[0]))
                    s['four_end_rejoin']+=1
                else:
                    pieces.append(backs[0]|backs[1])
                    s['back_pair']+=1
            elif len(p['data'])==2:
                s['only_one_side_acted']+=1
            else:
                s['one_request']+=1
            after=components(self.V,list(current.values())+links)
            rest=region-frozenset().union(*pieces)
            assert rest and after==(start-{region})|frozenset(pieces)|{rest}
            s['surviving_operations']+=1

def main(quick=False):
    r=Random(3489207)
    s=Counter()
    for k in range(180 if quick else 2400):
        mode=k%3
        t=SwitchTest(r.randrange(7,42),r,mode).prepare(dense=k%5==0)
        s['hierarchies']+=1
        s['eligible_blocks']+=len(t.A)
        for _ in range(2):
            t.top(s)
            t.double(s)
    for _ in range(15 if quick else 300):
        t=SwitchTest(32,r,0).nested_witness()
        t.double(s,True)
        s['fixed_nested_inputs']+=1
    for key,v in sorted(s.items()):
        print(f'{key}={v}')
    assert all(s[key] for key in ('four_end_rejoin','double_nested','back_pair','top_exact_cuts'))
    return s

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--quick',action='store_true')
    main(p.parse_args().quick)

