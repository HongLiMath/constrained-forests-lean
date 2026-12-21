"""Small exact reference for the local growth and reverse expansion in the growth-history argument.

A vertex set is a bit mask. Costs and capacities are Fractions.  Growth,
reverse expansion and cost accounting are ordinary graph algorithms.
exact_unanchored() is an exponential comparator for small tests only, not a
routine required by the approximation proof. No outside files are needed.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from heapq import heappop, heappush

def bits(m):
    while m:
        lo=m&-m
        yield lo.bit_length()-1
        m-=lo

@dataclass(frozen=True)
class Edge:
    u: int
    v: int
    c: F
    y: F
    def __post_init__(self):
        object.__setattr__(self,'c',F(self.c))
        object.__setattr__(self,'y',F(self.y))

@dataclass(frozen=True)
class Port:
    v: int
    y: F
    def __post_init__(self):
        object.__setattr__(self,'y',F(self.y))

def parts(n, edges, chosen, cells=()):
    parent=list(range(n))
    def root(v):
        while v!=parent[v]:
            parent[v]=parent[parent[v]]
            v=parent[v]
        return v
    for cell in cells:
        g=bits(cell)
        v=next(g)
        for w in g:
            parent[root(w)]=root(v)
    for i in chosen:
        e=edges[i]
        a,b=root(e.u),root(e.v)
        parent[b]=a
    d={}
    for v in range(n):
        a=root(v)
        d[a]=d.get(a,0)|(1<<v)
    return tuple(sorted(d.values()))

def at(n, cells):
    r=[0]*n
    for S in cells:
        for v in bits(S):
            r[v]=S
    assert all(r)
    return r

def crosses(S,e):
    return ((S>>e.u)^(S>>e.v))&1

def paths(n, edges, length, src):
    adj=[[] for _ in range(n)]
    for i,e in enumerate(edges):
        w=length[i]
        assert w>=0
        adj[e.u].append((e.v,i,w))
        adj[e.v].append((e.u,i,w))
    dist=[None]*n
    dist[src]=F(0)
    stack=[(F(0),src)]
    par=[None]*n
    while stack:
        a,u=heappop(stack)
        if a!=dist[u]:
            continue
        for v,i,w in adj[u]:
            if dist[v] is None or dist[v]>a+w:
                par[v]=(u,i)
                dist[v]=a+w
                heappush(stack,(dist[v],v))
    return dist,par

@dataclass
class Interval:
    cells: tuple
    at: list
    active: set
    left: F
    dt: F
    merge: tuple

@dataclass
class Trial:
    n: int
    edges: list
    arms: list
    need: object
    lam: F
    name: str=''
    def __post_init__(self):
        self.V=(1<<self.n)-1
        self.P=sum(1<<v for v in range(self.n) if self.need(1<<v))
        self.r=sum((a.y for a in self.arms),F(0))
        self.t=2-F(self.lam)
        self.I=sum((e.c*e.y for e in self.edges),F(0))
        assert not self.need(self.V) and self.P.bit_count()>=2
        assert all(0<=e.u<self.n and 0<=e.v<self.n and e.c>=0 and e.y>0 for e in self.edges)
        assert all(a.y>0 for a in self.arms)
    def p(self,A):
        return sum((e.y for e in self.edges if crosses(A,e)),F(0))
    def a(self,A):
        return sum((a.y for a in self.arms if A>>a.v&1),F(0))
    def cost(self,chosen):
        return sum((self.edges[i].c for i in chosen),F(0))
    def check(self,exhaustive=True):
        assert F(0)<self.lam<=F(1,4) and self.r<self.t
        assert parts(self.n,self.edges,range(len(self.edges)))==(self.V,)
        if exhaustive:
            for A in range(1,self.V):
                p,a=self.p(A),self.a(A)
                assert bool(self.need(A))==bool(self.need(A&self.P))
                if self.need(A):
                    assert p+a>=2
                if (A&self.P)!=self.P:
                    assert p>=a
                    if A&self.P:
                        assert p+min(a,self.r-a)>=self.t
        return self

class Growth:
    def __init__(self,trial):
        q=self.q=trial
        self.frames=[]
        rem=[e.c for e in q.edges]
        init=tight={i for i,w in enumerate(rem) if w==0}
        self.loads=[[F(0),F(0)] for _ in q.edges]
        self.Y=self.D=self.E=F(0)
        self.inactive=[F(0) for _ in q.arms]
        while True:
            cs=parts(q.n,q.edges,tight)
            vmap=at(q.n,cs)
            act={S for S in cs if q.need(S)}
            if not act:
                break
            assert len(act)>=2
            growing=[]
            for i,e in enumerate(q.edges):
                a,b=vmap[e.u],vmap[e.v]
                if a!=b and (a in act or b in act):
                    growing.append((i,int(a in act),int(b in act)))
            dt=min(rem[i]/(x+y) for i,x,y in growing)
            assert dt>0
            for i,x,y in growing:
                self.loads[i][0]+=x*dt
                self.loads[i][1]+=y*dt
                rem[i]-=(x+y)*dt
            add=tuple(i for i,x,y in growing if not rem[i])
            self.frames.append(Interval(cs,vmap,act,self.D,dt,add))
            self.Y+=len(act)*dt
            self.E+=dt*sum(q.p(A)+q.a(A)-2 for A in act)
            self.D+=dt
            for j,a in enumerate(q.arms):
                if vmap[a.v] not in act:
                    self.inactive[j]+=dt
            tight=tight.union(add)
        self.d=rem
        self.initial=tuple(init)
        self.final=cs
        self.C={C:max([f.left+f.dt for f in self.frames
                         if any(A&C for A in f.active)]+[F(0)])
                for C in cs if C&q.P}
        self.K0=2*self.Y-2*self.D
        self.dist={}
        self.links={}
        for v in bits(q.P):
            self.dist[v],self.links[v]=paths(q.n,q.edges,rem,v)
        self.H,self.v=min((sum((a.y*self.dist[v][a.v] for a in q.arms),F(0)),v)
                          for v in bits(q.P))
        self.S=sum((e.y*w for e,w in zip(q.edges,rem)),F(0))-self.H
        self.b0=[self.inactive[i]+self.dist[self.v][a.v]
                 for i,a in enumerate(q.arms)]
        assert all(u+v+w==e.c for (u,v),w,e in zip(self.loads,self.d,q.edges))
        assert all(x>=0 for x in (self.E,self.S,self.K0))
        assert q.I-sum(a.y*b for a,b in zip(q.arms,self.b0))==2*self.Y-q.r*self.D+self.E+self.S
        assert self.D<=sum(self.C.values(),F(0))<=self.Y/2
    def reverse(self,chosen_ports=(),bought=(),root=None):
        q=self.q
        ids=list(chosen_ports)
        required=0
        for i in ids:
            required|=1<<q.arms[i].v
        initial=set(bought)
        use=set()
        if required.bit_count()>=2:
            root=self.v if root is None else root
            for v in bits(required):
                while v!=root:
                    v,i=self.links[root][v]
                    use.add(i)
        def ok(S):
            return (not q.need(S)) and (S&required in [0,required])
        def prune(cells,edge_set):
            def valid(used):
                return all(ok(S) for S in parts(q.n,q.edges,used|initial,cells))
            assert valid(edge_set)
            for i in sorted(edge_set,key=lambda j:(-q.edges[j].c,j)):
                if valid(edge_set-{i}):
                    edge_set.remove(i)
            assert valid(edge_set)
        prune(self.final,use)
        growth_charge=F(0)
        mark_integral=F(0)
        for f in reversed(self.frames):
            use.update(f.merge)
            prune(f.cells,use)
            cur=parts(q.n,q.edges,initial,f.cells)
            index=at(q.n,cur)
            marked={index[next(bits(A))] for A in f.active}
            mark_integral+=f.dt*len(marked)
            deg={A:0 for A in cur}
            original_charges=0
            for i in use:
                e=q.edges[i]
                a,b=index[e.u],index[e.v]
                assert a!=b
                deg[a]+=1
                deg[b]+=1
                original_charges+=int(f.at[e.u] in f.active)+int(f.at[e.v] in f.active)
            assert all(A in marked or k!=1 or A&required for A,k in deg.items())
            inactive=sum(index[q.arms[j].v] not in marked for j in ids)
            assert original_charges<=sum(deg[A] for A in marked)<=2*len(marked)-2+inactive
            growth_charge+=f.dt*original_charges
        use.update(self.initial)
        prune((),use)
        spent=q.cost(use)
        assert spent<=growth_charge+sum(self.d[i] for i in use)
        if not initial and root is None or not initial and root==self.v:
            assert spent<=self.K0+sum(self.b0[j] for j in ids)
        if not ids:
            assert spent<=2*mark_integral-2*self.D
            if not initial:
                assert spent<=2*self.Y-2*sum(self.C.values(),F(0))
        return use|initial,mark_integral
    def premium(self,best):
        q=self.q
        C0=q.cost(best)
        assert C0<=self.K0
        b=[u+(self.K0-C0)/2 for u in self.b0]
        K=q.I-sum(a.y*z for a,z in zip(q.arms,b))
        gain=(2-q.r)*self.D+self.E+self.S+(1-q.r/2)*(self.K0-C0)
        assert K-C0==gain>=0
        return b,K,C0
    def expand(self,chosen_ports,best):
        b,K,C0=self.premium(best)
        if len(chosen_ports)<=1:
            F0=set(best)
        else:
            F0,_=self.reverse(chosen_ports)
        assert self.q.cost(F0)<=C0+sum(b[i] for i in chosen_ports)
        comp=parts(self.q.n,self.q.edges,F0)
        assert all(not self.q.need(X) for X in comp)
        m=at(self.q.n,comp)
        assert len({m[self.q.arms[i].v] for i in chosen_ports})<=1
        return F0

def exact_unanchored(q):
    """Exponential bitmask DP. A separate comparator for unit tests only."""
    order=sorted(range(len(q.edges)),key=lambda i:q.edges[i].c)
    @lru_cache(None)
    def mst(mask):
        root={v:v for v in bits(mask)}
        def find(v):
            while root[v]!=v:
                v=root[v]
            return v
        ans=[]
        for i in order:
            e=q.edges[i]
            if e.u in root and e.v in root:
                u,v=find(e.u),find(e.v)
                if u!=v:
                    ans.append(i)
                    root[u]=v
        if len(ans)+1==len(root):
            return q.cost(ans),tuple(ans)
        return None
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return F(0),()
        lo=mask&-mask
        best=None
        A=mask
        while A:
            if lo&A and not q.need(A):
                tree=mst(A)
                if tree is not None:
                    other=solve(mask^A)
                    if other is not None:
                        cand=(tree[0]+other[0],tree[1]+other[1])
                        if best is None or cand<best:
                            best=cand
            A=(A-1)&mask
        return best
    ans=solve(q.V)
    assert ans is not None
    return ans[0],set(ans[1])

