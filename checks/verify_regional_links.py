"""Small exact tests of the regional cover and restricted tables."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations,chain
from random import Random
import networkx as nx
from regional_links import pair,tree_cuts,crosses,short_cover

C=Counter()

def subsets(z):
    z=sorted(z)
    for mask in range(1<<len(z)):
        yield {x for i,x in enumerate(z) if (mask>>i)&1}

def single_fork(quick):
    """An internal path with two outside attachments.

    Enumerate all cross-link sets. Include every legal same-child chord:
    this also tests every possible endpoint choice for the third link,
    by testing the constancy of its trace on the middle gap.
    """
    n=4 if quick else 5
    for i,j in ((0,n-1),(1,n-1),(1,2),(2,2)):
        kids=[set(range(n)),{n},{n+1}]
        assert i<n and j<n
        T=nx.path_graph(n)
        marked=set(T.edges())
        T.add_edges_from([(i,n),(j,n+1)])
        options=[(a,b) for a in range(n) for b in (n,n+1)]
        for links in subsets(options):
            ends={a for a,b in links}
            inner=set(combinations(sorted(ends),2))
            if i==2 and j==2 and quick: inner=set()
            short_cover(T,kids,marked,links,inner,C)
            C['exhaustive_forks']+=1
    # Without the extra same-child link no cross link can hit the path.
    T=nx.path_graph(n)
    marked=set(T.edges())
    T.add_edges_from([(0,n),(n-1,n+1)])
    purchase,_=short_cover(T,kids,marked,{(0,n),(n-1,n+1)},{(0,n-1)},C)
    assert purchase=={(0,n-1)}
    C['gap_counterexample']+=1

def pick(rng,U): return rng.choice(sorted(U))
def span(rng,groups,path):
    out=[]
    for i in range(1,len(groups)):
        j=i-1 if path else rng.randrange(i)
        left=max(groups[j]) if path else pick(rng,groups[j])
        right=min(groups[i]) if path else pick(rng,groups[i])
        out.append(pair(left,right))
    return out

def forest_case(rng,case):
    """Construct a merged zone with two or more layers and two different trees."""
    # One base capacity unit, with d=2^-18 and beta=2^-32.
    U=2**48
    d=U//2**18
    beta=U//2**32
    count=rng.randint(3,10)
    n=0
    T=nx.Graph()
    sharp=nx.Graph()
    frontier=[]
    ordinary=set()
    for _ in range(count):
        end=n+rng.randint(2,8)
        group=frozenset(range(n,end))
        frontier.append(group)
        for a,b in span(rng,[{j} for j in range(n,end)],case%3!=0):
            T.add_edge(a,b)
            sharp.add_edge(a,b)
            ordinary.add((a,b))
        n=end
    nodes=frontier[:]
    rec={}
    backups=set()
    while len(nodes)>1:
        k=rng.randint(2,min(len(nodes),4))
        if len(nodes)>3 and k==len(nodes): k-=1
        start=rng.randint(0,len(nodes)-k)
        kids=nodes[start:start+k]
        D=frozenset().union(*kids)
        chunk=span(rng,kids,case%4==0)
        sharp.add_edges_from(chunk)
        backups.update(chunk)
        O={v:i for i,kid in enumerate(kids) for v in kid}
        options=list(combinations(sorted(D),2))
        between=[(a,b) for a,b in options if O[a]!=O[b]]
        short=set(chunk)|{e for e in between if rng.randrange(12)==0}
        ends=set(chain.from_iterable(short))
        inside={(a,b) for a,b in options if O[a]==O[b] and a in ends and b in ends
                and rng.randrange(3)==0}
        rec[D]=kids,short,inside,between
        nodes[start:start+k]=[D]
    if case%3==0:
        T.add_edges_from(span(rng,frontier,False))
    else:
        # Change attachment vertices. T need not coincide with the backups.
        owner={v:A for A in frontier for v in A}
        for a,b in sorted(backups):
            if rng.randrange(3)==0:
                a,b=pick(rng,owner[a]),pick(rng,owner[b])
            T.add_edge(a,b)
    # Add an outside vertex linked to all leaves of T sharp. Every cut
    # has at least two capacity units, even with many external contacts.
    Y=Counter({pair(a,b):U for a,b in sharp.edges()})
    for a in sharp:
        if sharp.degree(a)==1: Y[a,n]=U
    thin=Counter()
    available=set()
    for D,(kids,short,inside,between) in rec.items():
        available.update(short|inside)
        for e in short: Y[e]+=rng.randrange(max(2,beta//50))
        for e in rng.sample(between,min(2,len(between))):
            thin[e]+=rng.choice([0,1,beta//1000,2*d])
            Y[e]+=thin[e]
    S=tree_cuts(sharp)
    TT=tree_cuts(T)
    Aof={e:A for A in frontier for e in ordinary if e[0] in A}
    assert set(S)==ordinary|backups
    def val(B,e):
        return sum(q for (a,b),q in Y.items() if a in B and b in B
                   and crosses(S[e],(a,b)))-U
    purchased=set(backups)
    for D,(kids,short,inside,between) in rec.items():
        E=set()
        r=[]
        tree=sharp.subgraph(D)
        for B in kids:
            r.append(sum(q for e,q in Y.items() if crosses(B,e)))
            E.update(e for e in ordinary if e[0] in B and val(B,e)<=d)
        add,bounds=short_cover(tree,kids,E,short,inside,C)
        for (segs,leaves,deg),out in zip(bounds,r):
            assert leaves*(U-d)<=out
            assert segs*U<=4*out+deg*U
        assert len(add)*U<=30*(len(kids)*U+sum(q-2*U for q in r))
        purchased.update(add)
    for e in ordinary:
        C['original_splits']+=1
        if any(crosses(TT[e],a) for a in backups):
            C['backup_hits']+=1
            continue
        assert S[e]==TT[e]
        C['unchanged_splits']+=1
        if val(Aof[e],e)>=beta: continue
        if not any(crosses(TT[e],a) for a in available): continue
        C['short_witnesses']+=1
        if not any(crosses(TT[e],a) for a in purchased):
            assert sum(q for a,q in thin.items() if crosses(TT[e],a))>=beta//256
            C['paid_by_thin']+=1
        else: C['paid_by_short']+=1
    C['merged_zones']+=1
    C['nested_zones']+=int(len(rec)>1)

def min_extension(g,terminals,ones):
    free=set(g)-set(terminals)
    assert len(free)<=12
    return min(sum(t['m'] for a,b,t in g.edges(data=True) if crosses(ones|A,(a,b)))
               for A in subsets(free))

def add(g,a,b,price,m):
    if a==b: return
    if g.has_edge(a,b):
        g[a][b]['m']+=m
        g[a][b]['p']=min(price,g[a][b]['p'])
    else: g.add_edge(a,b,p=price,m=m)

def restricted(rng,case):
    """A physical green network with far classes linked by foreign edges.

    Check the metric on the quotient, the cost charged to foreign edges
    and domination of the original cut function for every permitted trace.
    """
    p=10
    k=rng.randint(2,4)
    g=nx.Graph()
    terminal=set()
    green=[]
    for i in range(k):
        # Two terminal pairs joined by a short distance. Only green
        # interiors are forced in the quotient. Other edges are foreign.
        a=4*i
        terminal.update(range(a,a+4))
        for offset in (0,2):
            v=4*k+2*i+offset//2
            for t in (a+offset,a+offset+1):
                add(g,t,v,rng.randint(1,9),rng.randint(1,6))
                green.append(pair(t,v))
        add(g,a+1,a+2,rng.randint(11,95),rng.randint(1,8))
        if i:
            add(g,a-1,a,rng.randint(110,160),rng.randint(1,8))
    for j in range(2):
        x=6*k+j
        for i in rng.sample(range(k),2):
            v=rng.choice([4*i,4*k+2*i,4*k+2*i+1])
            add(g,x,v,rng.randint(50,100),rng.randint(1,6))
    dist=dict(nx.all_pairs_dijkstra_path_length(g,weight='p'))
    uf=nx.utils.UnionFind(g)
    for u,v in combinations(terminal,2):
        if dist[u][v]<=10*p: uf.union(u,v)
    labels={v:uf[v] for v in terminal}
    for a,b in green: uf.union(a,b)
    groups={}
    for a in terminal: groups.setdefault(uf[a],set()).add(a)
    for u,v in combinations(terminal,2):
        assert (labels[u]==labels[v])==(uf[u]==uf[v])
    h=nx.Graph()
    h.add_nodes_from(uf[t] for t in g)
    raw=0
    for a,b,t in g.edges(data=True):
        if pair(a,b) in green: continue
        raw+=t['p']*t['m']
        add(h,uf[a],uf[b],2*t['p'],t['m'])
    assert sum(t['p']*t['m'] for a,b,t in h.edges(data=True))<=2*raw
    K=nx.Graph()
    for a,b in combinations(groups,2):
        w,u,v=min((dist[u][v],u,v) for u in groups[a] for v in groups[b])
        assert w>10*p
        K.add_edge(a,b,p=w,link=(u,v))
    traces=[]
    for on in subsets(groups):
        if min(groups) in on or not on: continue
        original={v for a in on for v in groups[a]}
        before=min_extension(g,terminal,original)
        after=min_extension(h,groups,on)
        assert before<=after
        C['strict_cut_increases']+=int(before<after)
        traces.append((on,original))
        C['restricted_traces']+=1
    for a,b in combinations(groups,2):
        path=nx.shortest_path(K,a,b,weight='p')
        links=[K[u][v]['link'] for u,v in zip(path,path[1:])]
        cost=sum(dist[x][y] for x,y in links)
        assert cost==nx.shortest_path_length(K,a,b,weight='p')
        assert cost<=nx.shortest_path_length(h,a,b,weight='p')
        C['class_closure_shortens']+=int(cost<K[a][b]['p'])
        for on,original in traces:
            if crosses(on,(a,b)):
                assert any(crosses(original,e) for e in links)
                C['lifted_demands']+=1
    C['restricted_networks']+=1

def main(quick):
    rng=Random(20319304)
    single_fork(quick)
    for i in range(40 if quick else 540): forest_case(rng,i)
    for i in range(6 if quick else 120): restricted(rng,i)
    assert C['gap_links']>0 and C['unchanged_splits'] and C['short_witnesses']
    assert C['class_closure_shortens'] and C['strict_cut_increases']
    for key,val in sorted(C.items()): print(f'{key}={val}')

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    main(ap.parse_args().quick)

