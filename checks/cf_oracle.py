"""Finite exact testbed for GW proper functions, rows, budgets and contraction.

This is NOT an implementation of the full approximation algorithm. For
small-instance tests, it can enumerate all rows and call an exact dynamic
program or a plain growth solution for a local decision. The inverse steps
do not use the exponential comparator. Input edges use the Edge class in
port_growth, the y field is not used until a capacity vector is supplied.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from math import lcm
from dataclasses import dataclass
from port_growth import Growth, Trial, Edge, Port, bits, at, parts, crosses, exact_unanchored

def dot(x,y):
    return sum((a*b for a,b in zip(x,y)),F(0))

def partial_families(S):
    """All disjoint families, nonempty blocks, background is optional."""
    if not S:
        yield ()
        return
    seed=S&-S
    for rest in partial_families(S^seed):
        yield rest
        yield (seed,)+rest
        for i,B in enumerate(rest):
            yield rest[:i]+(B|seed,)+rest[i+1:]

def labels(n,blocks):
    d=[0]*n
    for j,B in enumerate(blocks,1):
        for a in bits(B):
            assert not d[a]
            d[a]=j
    return d

@dataclass(frozen=True)
class Row:
    kind: int
    blocks: tuple
    a: tuple
    b: int
    def satisfied(self,x):
        return dot(self.a,x)>=self.b
    def recover(self,edges,n,need):
        """Check the row on the original graph, including coefficient bounds."""
        assert all(self.b>0 and 0<=a<=4 for a in self.a)
        assert self==make_row(self.kind,self.blocks,n,edges,need)
        return self

def make_row(kind,blocks,n,edges,need):
    d=labels(n,blocks)
    assert all(need(B) for B in blocks)
    if kind==1:
        assert len(blocks)==1
        return Row(kind,blocks,tuple(crosses(blocks[0],e) for e in edges),1)
    if kind==2:
        assert len(blocks)==3 and 0 not in d
        return Row(kind,blocks,tuple(int(d[e.u]!=d[e.v]) for e in edges),2)
    assert kind==3
    def coeff(i,j):
        if i==j: return 0
        if not i or not j: return 2
        return 4-int(need(blocks[i-1]|blocks[j-1]))
    return Row(kind,blocks,tuple(coeff(d[e.u],d[e.v]) for e in edges),2*len(blocks))

def all_rows(n,edges,need):
    V=(1<<n)-1
    for A in range(1,(V>>1)+1):
        if need(A):
            yield make_row(1,(A,),n,edges,need)
    for blocks in partial_families(V):
        if len(blocks)<2 or not all(map(need,blocks)):
            continue
        if len(blocks)==3 and sum(blocks)==V:
            yield make_row(2,blocks,n,edges,need)
        yield make_row(3,blocks,n,edges,need)

def gh_check(n,edges,need,x):
    """Exact rational cut check by a Gomory-Hu tree."""
    import networkx as nx
    if n==1:
        return
    d=lcm(*(F(w).denominator for w in x))
    g=nx.Graph()
    g.add_nodes_from(range(n))
    for v in range(1,n):
        g.add_edge(v-1,v,capacity=0)
    for e,w in zip(edges,x):
        g.add_edge(e.u,e.v,capacity=g.get_edge_data(e.u,e.v,default={}).get('capacity',0)+int(w*d))
    tree=nx.gomory_hu_tree(g,capacity='capacity')
    for u,v,value in list(tree.edges(data='weight')):
        if value>=d: continue
        tree.remove_edge(u,v)
        S=sum(1<<i for i in nx.node_connected_component(tree,u))
        tree.add_edge(u,v,weight=value)
        if need(S):
            row=make_row(1,(S,),n,edges,need)
            assert dot(row.a,x)==F(value,d)<1
            return row
    return None

def grid(n,edges,x):
    m=len(edges)
    q=(n+m+2)**5
    return tuple(F((q*F(w))//1,q-m) for w in x)

def project(v,c,B):
    """Exact Euclidean projection on the budget box, using breakpoints."""
    assert B>=0 and all(k>=0 for k in c)
    def cap(z):
        return min(F(1),max(F(0),z))
    def point(t):
        return tuple(cap(a-t*k) for a,k in zip(v,c))
    x=point(F(0))
    if dot(c,x)<=B:
        return x
    knots=sorted({F(0)}|{F(a-level,k) for a,k in zip(v,c) if k
                          for level in [0,1] if a>level})
    lo,hi=0,len(knots)-1
    while hi>lo+1:
        j=(lo+hi)//2
        if dot(c,point(knots[j]))>B:
            lo=j
        else:
            hi=j
    a,b=knots[lo],knots[hi]
    cost1,cost2=dot(c,point(a)),dot(c,point(b))
    assert cost1>B>=cost2
    t=a+(b-a)*(cost1-B)/(cost1-cost2)
    y=point(t)
    assert dot(c,y)==B
    return y

def distance(v,p):
    return sum((a-b)**2 for a,b in zip(v,p))

def update(v,c,B,eta,row,witness=None,aggressive=False):
    """One update. aggressive=True is an optional acceleration for tests."""
    m=len(c)
    x=tuple(min(F(1),(1+eta)*w) for w in v)
    assert not row.satisfied(x)
    d=eta/(1+eta)
    gap=row.b-dot(row.a,v)
    assert gap>=d and 0<dot(row.a,row.a)<=16*m
    step=gap/dot(row.a,row.a) if aggressive else d/(16*m)
    y=project([w+step*a for w,a in zip(v,row.a)],c,B)
    if witness is not None:
        assert row.satisfied(witness) and dot(c,witness)<=B
        assert distance(y,witness)<=distance(v,witness)-d**2/(16*m)
    return y

def maploc(cell,pts):
    return sum(1<<pts[i] for i in bits(cell))

def mask_image(cell,cells):
    return sum(cells[i] for i in bits(cell))

def smallest_trace(n,edges,need,lam):
    """Exhaustive substitute for the constrained min-cut search."""
    P=sum(1<<v for v in range(n) if need(1<<v))
    if not P: return 0
    opts=[]
    for A in range(1,1<<n):
        if not (P&A): continue
        cap=sum((e.y for e in edges if crosses(A,e)),F(0))
        if cap<2-lam:
            opts.append(((A&P).bit_count(),cap,A.bit_count(),A))
    return min(opts)[-1]

def contract_all(n,edges,need,lam,y,st=None,comparator=False):
    """Perform every contraction, expand and check every invariant.

    y denotes the doubled capacity, already rounded. Input graph is allowed
    to have zero-support edges; only its positive support is used.
    """
    if st is None: st=Counter()
    cells=[1<<v for v in range(n)]
    ids=[i for i,w in enumerate(y) if w>0]
    curr=[Edge(edges[i].u,edges[i].v,edges[i].c,y[i]) for i in ids]
    initial=sum((e.y*e.c for e in curr),F(0))
    reductions=[]
    totalK=totalC=F(0)
    while True:
        need_now=lambda s,cells=cells: need(mask_image(s,cells))
        count=len(cells)
        term=sum(need_now(1<<i) for i in range(count))
        for S in range(1,1<<count):
            if need_now(S): assert sum(e.y for e in curr if crosses(S,e))>=2
        U=smallest_trace(count,curr,need_now,lam)
        if not U: break
        assert not need_now(U)
        pts=list(bits(U))
        key={u:v for v,u in enumerate(pts)}
        local=[]
        inside=[]
        outside=[]
        arms=[]
        for i,e in enumerate(curr):
            if e.u in key and e.v in key:
                local.append(Edge(key[e.u],key[e.v],e.c,e.y))
                inside.append(i)
            elif crosses(U,e):
                outside.append(i)
                a=e.u if e.u in key else e.v
                arms.append(Port(key[a],e.y))
        trial=Trial(len(pts),local,arms,lambda s,points=pts,f=need_now:f(maploc(s,points)),lam)
        trial.check()
        growth=Growth(trial)
        best,_=growth.reverse()
        if comparator:
            _,best=exact_unanchored(trial)
        premium,K,C=growth.premium(best)
        st['contractions']+=1
        if growth.q.r: st['nonempty_boundary']+=1
        if K>C: st['strict_drop']+=1
        for U1 in pts:
            assert (1<<U1)&U
        next_cells=[c for i,c in enumerate(cells) if i not in key]+[mask_image(U,cells)]
        assert len(next_cells)<count
        assert sum(need(c) for c in next_cells)<=term-2
        idx=[next(j for j,A in enumerate(next_cells) if A&c) for c in cells]
        surcharge=dict(zip(outside,premium))
        next_graph=[]
        new_ids=[]
        for i,e in enumerate(curr):
            if idx[e.u]!=idx[e.v]:
                next_graph.append(Edge(idx[e.u],idx[e.v],e.c+surcharge.get(i,F(0)),e.y))
                new_ids.append(ids[i])
        decrement=sum(e.c*e.y for e in curr)-sum((e.c*e.y for e in next_graph),F(0))
        assert decrement==K>=C
        totalK+=K
        totalC+=C
        reductions.append((cells,ids,curr,inside,outside,growth,best))
        cells,ids,curr=next_cells,new_ids,next_graph
    assert totalK<=initial and totalC<=totalK
    st['runs']+=1
    st['max_depth']=max(st['max_depth'],len(reductions))
    chosen=set()
    bound=F(0)
    cost=F(0)
    for cells,ids,curr,inside,outside,growth,best in reversed(reductions):
        R=[i for i,j in enumerate(outside) if ids[j] in chosen]
        st['actual_'+str(min(3,len(R)))]+=1
        if len(R)>=2:
            st['different_actual_sites']+=int(len({growth.q.arms[i].v for i in R})>=2)
        expanded=growth.expand(R,best)
        chosen.update(ids[inside[i]] for i in expanded)
        def feasible(ch):
            return all(not need(mask_image(S,cells)) for S in
                parts(len(cells),curr,[i for i,j in enumerate(ids) if j in ch]))
        assert feasible(chosen)
        costnew=sum((e.c for e,i in zip(curr,ids) if i in chosen),F(0))
        assert costnew<=cost+growth.q.cost(best)
        bound+=growth.q.cost(best)
        for j in sorted(chosen):
            if feasible(chosen-{j}):
                chosen.remove(j)
        cost=sum((e.c for e,i in zip(curr,ids) if i in chosen),F(0))
        assert cost<=costnew<=bound
    assert all(not need(S) for S in parts(n,edges,chosen))
    assert cost==sum((edges[i].c for i in chosen),F(0))<=totalC<=initial
    return chosen,totalC,totalK,initial

