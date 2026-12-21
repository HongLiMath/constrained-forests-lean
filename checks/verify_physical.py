"""Checks for terminal cut separation, premiums and the connection-table LP.
The LP checks use scipy (HiGHS) with a tolerance, all network computations
in the first part and the cuts supplied to the LP use integer capacities.
No implementation of the polygon representation is needed.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random
import networkx as nx
from scipy.optimize import linprog

R = Random(8976321)
stat = Counter()

def add(G,u,v,b):
    if u!=v:G.add_edge(u,v,capacity=b+G.get_edge_data(u,v,{}).get('capacity',0))

def cuts(G):
    P=list(G)
    for i in range(1,(1<<len(P))-1):
        A=frozenset(x for j,x in enumerate(P) if i>>j&1)
        yield A,sum(d['capacity'] for u,v,d in G.edges(data=True) if (u in A)!=(v in A))

def grouped(seed):
    # T deliberately omits all isolated terminal equivalence classes.
    n=R.randint(5,10); p=R.randint(4,14)
    G=nx.Graph()
    for v in range(1,n):add(G,v,R.randrange(v),R.randint(1,p))
    for _ in range(R.randint(0,2*n)):add(G,*R.sample(range(n),2),R.randint(1,p//2+1))
    for _ in range(2):
        A=R.sample(range(n),R.randint(2,4))
        for u,v in zip(A,A[1:]+A[:1]):add(G,u,v,(p+1)//2)
    if seed%2:
        G=nx.Graph()
        p=R.randint(12,28)
        n=R.randint(7,10)
        size=R.choice([2,3])
        cells=[list(range(j,min(j+size,n))) for j in range(0,n,size)]
        for j,A in enumerate(cells):
            if len(A)>1:
                for u,v in zip(A,A[1:]+A[:1]):add(G,u,v,(p+1)//2)
            if j:
                prev=R.choice(cells[:j])
                total=R.randint(2,p-1)
                n1=R.randint(0,total)
                add(G,A[-1],prev[0],n1)
                add(G,A[0],prev[-1],total-n1)
        # A randomly chosen cell can be a Steiner region.
    th=p-1
    T=set()
    for u,v in combinations(G,2):
        if nx.minimum_cut_value(G,u,v)>=p:T.update((u,v))
    if seed%2 and len(cells)>2 and R.randrange(2):T.difference_update(R.choice(cells))
    g=F(0); w=F(0); start=F(0); paid=F(0)
    while T:
        tab=dict(cuts(G))
        E=nx.gomory_hu_tree(G)
        H=nx.Graph()
        H.add_nodes_from(G)
        H.add_edges_from((a,b) for a,b in E.edges if E[a][b]['weight']>th)
        base={v:i for i,A in enumerate(nx.connected_components(H)) for v in A}
        D=nx.Graph()
        D.add_nodes_from(set(base.values()))
        D.add_edges_from((base[u],base[v]) for u,v in E.edges if base[u]!=base[v])
        live={base[t] for t in T}
        while True:
            ends=[i for i in D if i not in live and D.degree(i)<=1]
            if not ends:break
            D.remove_nodes_from(ends)
        leaf=R.choice([v for v in D if D.degree(v)<=1])
        P={i for i in T if base[i]==leaf}
        assert len(P)>=2
        r,U=min([(c,A) for A,c in tab.items() if A&T==P]+
                ([(0,frozenset(G))] if P==T else []),key=lambda z:z[0])
        assert r<=th
        assert nx.is_connected(G.subgraph(U))
        for a,b in combinations(P,2):
            assert min(c for X,c in tab.items() if (a in X)!=(b in X))>=p
        for X in tab:
            if X<=U and not X&P:
                assert tab[U-X]>=r
                stat['steiner_traces']+=1
        T-=P
        Z=nx.Graph();Z.add_nodes_from(set(G)-U)
        q=max(G)+1
        for a,b,d in G.edges(data=True):
            add(Z,q if a in U else a,q if b in U else b,d['capacity'])
        for a,b in combinations(T,2):
            old=min(c for X,c in tab.items() if (a in X)!=(b in X))
            new=nx.minimum_cut_value(Z,a,b)
            assert new>=old and (old>th or old==new)
            stat['remaining_pairs']+=1
        W=R.randint(1,999);gain=F(W*R.randint(1,10),11)
        # This test deliberately uses up to r different exterior copies.
        k=R.randint(0,r)
        w+=W;g+=gain
        start+=W-F(2*r,p)*gain/8
        paid+=W-gain*(k<=8)-k*gain/8
        assert paid<=w-g<=start-3*g/4
        stat['many_ports']+=int(k>8);stat['blocks']+=1
        stat['exterior']+=int(r>0)
        G=Z
    stat['graphs']+=1

def table(seed):
    n=R.randint(4,8)
    G=nx.Graph()
    P=list(range(n))
    R.shuffle(P)
    for i,j in zip(P,P[1:]+P[:1]):add(G,i,j,100+R.randint(0,6))
    for _ in range(R.randrange(n+1)):add(G,*R.sample(P,2),R.randrange(1,12))
    terms=set(R.sample(P,R.randint(3,n)))
    origin=min(terms)
    family=set()
    for A,c in cuts(G):
        if c<=220 and origin not in A and A&terms:family.add(A&terms)
    N=nx.Graph()
    labels=sorted(terms)+list(range(n,n+R.randint(1,4)))
    R.shuffle(labels)
    for i,v in enumerate(labels[1:]):add(N,v,R.choice(labels[:i+1]),R.randint(1,15))
    for _ in range(len(labels)):add(N,*R.sample(labels,2),R.randint(1,9))
    for a,b in N.edges:N[a][b]['cost']=R.randint(1,75)
    table=list(cuts(N))
    cap={A:min(c for B,c in table if B&terms==A) for A in family}
    links=list(combinations(sorted(terms),2))
    sep=[[int((u in A)!=(v in A)) for u,v in links] for A in cap]
    D=dict(nx.all_pairs_dijkstra_path_length(N,weight="cost"))
    prices=[D[i][j] for i,j in links]
    Z=sum(d["capacity"]*d["cost"] for u,v,d in N.edges(data=True))
    if sep:
        sol=linprog(prices,A_ub=[[-q for q in row] for row in sep],
                    b_ub=[-q for q in cap.values()],method="highs")
        assert sol.success
        assert all(sum(x*t for x,t in zip(sol.x,row))>=b-1e-7 for row,b in zip(sep,cap.values()))
        price=sum(x*p for x,p in zip(prices,sol.x))
        dual=sum(-x*b for x,b in zip(sol.ineqlin.marginals,cap.values()))
        assert abs(price-dual)<1e-6
        stat['rows']+=len(cap)
        stat['above_one']+=int(price>Z+1e-6)
        stat['tables']+=1
        return price/Z
    return 0

if __name__=='__main__':
    for i in range(670):grouped(i)
    print("maximum sampled LP ratio",max(table(i) for i in range(330)))
    print(stat)

