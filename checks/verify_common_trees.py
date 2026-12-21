"""Local universal-subtree refinement, heavy edges and block arithmetic.

Runs on small explicit distributions of spanning trees, with integer
capacities scaled by D. It tests the low-arity lemma separately from the
physical lifts and from the other parts of the proposed algorithm.
"""
from fractions import Fraction as F
from collections import Counter
from random import Random
from itertools import combinations
from argparse import ArgumentParser
import networkx as nx

H=10**4
D=H**16
theta=D//H**10
eta=D//H**5
tau=D//H**6
e0=D//H**3
omega=D//H**14

def pair(i,j):
    return (i,j) if i<j else (j,i)
def edges(path):
    return frozenset(pair(a,b) for a,b in zip(path,path[1:]))
def graph(n,t):
    g=nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(t)
    return g

def bits(m):
    while m:
        a=m&-m
        yield a.bit_length()-1
        m-=a

def table(n,terms):
    total=Counter()
    for t,w in terms.items():
        assert w>0 and nx.is_tree(graph(n,t))
        for p in t:total[p]+=w
    return total
def full(n,y):
    w=Counter(y)
    deg=Counter()
    for (u,v),z in y.items():
        deg[u]+=z
        deg[v]+=z
    for i in range(n):
        assert deg[i]<=2*D
        w[i,n]=2*D-deg[i]
    assert sum(w[i,n] for i in range(n))==2*D
    return w

def closure(rows,children,a,b):
    S=a|b
    change=True
    while change:
        change=False
        for parents in rows:
            # Unique paths inside each retained tree.
            current=S
            seen=set()
            for v in bits(S):
                u=v
                while u!=-1 and u not in seen:
                    seen.add(u)
                    current|=1<<u
                    u=parents[u]
            if current&~S:
                S=sum(x for x in children if x&current)
                change=True
    return S

def treeparents(n,t):
    adj=[[] for i in range(n)]
    for a,b in t:
        adj[a].append(b)
        adj[b].append(a)
    rooteds=[]
    for i in range(n):
        stack=[i]
        par=[-2]*n
        par[i]=-1
        while stack:
            u=stack.pop()
            for v in adj[u]:
                if par[v]==-2:par[v]=u;stack.append(v)
        rooteds.append(par)
    return rooteds

def checks(n,prob,st):
    assert sum(prob.values())==D and len(prob)<=H**2
    y=table(n,prob)
    Y=full(n,y)
    high={t:w for t,w in prob.items() if w>=theta}
    st['discarded_trees']+=len(prob)-len(high)
    assert high
    q=table(n,high)
    kept=sum(high.values())
    assert kept>=D-D//H**8
    assert sum(c for edge,c in y.items() if q[edge]==0)<=2*D//H**7
    assert all(c*D*H**8<=y[e]*(H**8+3)*kept for e,c in q.items())
    parents=[treeparents(n,t) for t in high]
    V=(1<<n)-1
    nodes={V:tuple(1<<i for i in range(n))}
    todo=[V]
    while todo:
        U=todo.pop()
        children=nodes[U]
        if len(children)<3:continue
        for a,b in combinations(children,2):
            j=next(bits(a))
            S=closure([d[j] for d in parents],children,a,b)
            assert not (S&~U)
            if S==U: continue
            nodes[S]=tuple(x for x in children if x&S)
            nodes[U]=tuple(x for x in children if not x&S)+(S,)
            todo.extend([U,S])
            st['inserted_blocks']+=1
            break
    assert sum(len(ch)-1 for ch in nodes.values())==n-1
    def cut(S):
        return sum(z for (a,b),z in Y.items() if ((S>>a)^(S>>b))&1)
    if n<=11:
        assert min(cut(S) for S in range(1,V+1))==2*D
        st['raw_cut_checks']+=V
    done=Counter()
    for U,ch in nodes.items():
        k=len(ch)
        assert 2*D<=cut(U)<=2*D+tau
        for t in high:
            assert sum((U>>i&1)&(U>>j&1) for i,j in t)==U.bit_count()-1
        who={v:i for i,part in enumerate(ch) for v in bits(part)}
        pairs=Counter()
        qq=Counter()
        for (a,b),value in y.items():
            if a not in who or b not in who or who[a]==who[b]:continue
            p=pair(who[a],who[b])
            pairs[p]+=value
            qq[p]+=q[a,b]
            done[a,b]+=q[a,b]
        assert sum(qq.values())==kept*(k-1)
        assert all(not z or z>=theta for z in qq.values())
        if k<=12:
            for S in range(1,(1<<k)-1):
                if S.bit_count()<=1:continue
                weight=sum(z for (i,j),z in qq.items() if S>>i&1 and S>>j&1)
                assert weight<=kept*(S.bit_count()-1)-theta
                st['strict_subsets']+=1
        else:
            # Closure of any two current children must be the whole U.
            for a,b in combinations(ch,2):
                j=next(bits(a))
                assert closure([p[j] for p in parents],ch,a,b)==U
                st['closure_pairs']+=1
        G=graph(k,[ab for ab,x in pairs.items() if x>=eta])
        assert all(qq[pair(i,j)] for i,j in G.edges)
        assert sum(c for p,c in pairs.items() if c<eta)<=e0
        assert nx.is_connected(G)
        art=set(nx.articulation_points(G))
        blocks=list(nx.biconnected_components(G))
        B=nx.Graph()
        B.add_nodes_from(('b',i) for i in range(len(blocks)))
        for i,L in enumerate(blocks):
            for a in art&L:B.add_edge(('b',i),('a',a))
        assert nx.is_tree(B) and max(dict(B.degree()).values())<=2
        assert len(blocks)==len(art)+1
        for a in art:
            g=G.copy();g.remove_node(a)
            sides=list(nx.connected_components(g))
            assert len(sides)==2
            for side in sides:
                S=sum(ch[i] for i in side)
                off=sum(z for (i,j),z in Y.items()
                        if not ((U>>i)&1 and (U>>j)&1) and ((S>>i)^(S>>j))&1)
                assert cut(S)<=2*D+4*e0 and off>=D-4*e0
                st['articulation_sides']+=1
        wanted=next((L for L in blocks if len(L)>=22),None)
        if wanted:
            st['large_block']+=1
            L=G.subgraph(wanted).copy()
            usable=[(i,j) for i,j in L.edges
                    if nx.is_connected(L.subgraph(wanted-{i,j}))]
            assert all(sum(w in p for p in usable)>=2 for w in wanted)
            avoid=[(i,j) for i,j in usable if not ({i,j}&art)]
            for r,s in combinations(wanted,2):
                assert any(not {r,s}&{i,j} for i,j in avoid)
                st['avoid_pairs']+=1
            assert len(avoid)*omega*H<theta
            for i,j in avoid:
                assert nx.is_connected(G.subgraph(set(G)-{i,j}))
                assert cut(ch[i])+cut(ch[j])-pairs[pair(i,j)]+20*tau<4*D
                st['big_shapes']+=1
        else:
            if len(B)>1:
                a,b=[v for v in B if B.degree(v)==1]
                order=nx.shortest_path(B,a,b)
            else:order=[('b',0)]
            seq=[]
            for lab,i in order:
                w=blocks[i]-art if lab=='b' else {i}
                if not w: continue
                seq.append(sum(ch[t] for t in w))
                assert len(w)<=21
            assert sum(seq)==U
            for i,j in combinations(range(len(seq)+1),2):
                W=sum(seq[i:j])
                assert 2*D<=cut(W)<=2*D+20*e0
                st['chunk_intervals']+=1
        st['local_graphs']+=1
    assert done==q
    st['inputs']+=1

def cycle_mix(R,n,mode):
    rng=list(range(n));t=Counter()
    if mode==0:
        # Uniform cyclic permutations of one spanning tree. Its expected
        # degrees are all 2-2/n even when many vertices branch.
        path=[(v,R.randrange(v)) for v in range(1,n)]
        for shift in range(n):
            tree=frozenset(pair((i+shift)%n,(j+shift)%n) for i,j in path)
            t[tree]+=D//n
    elif mode==1:
        for _ in range(7):
            R.shuffle(rng)
            t[edges(rng)]+=D//8
    elif mode==2:
        # Several non-overlapping intervals are always connected.
        for _ in range(4):
            k=R.randrange(n//2+1)
            first=rng[:n//2]
            R.shuffle(first)
            t[edges(first+rng[n//2:])]+=D//6
    else:
        # Rare retained permutations destroy most common intervals but do
        # not enter the heavy graph.
        for j in range(3):
            R.shuffle(rng)
            t[edges(rng)]+=(j+1)*theta
        rng=list(range(n))
    missing=D-sum(t.values())
    if missing:
        p=edges(range(n))
        t[p]+=missing
    # For mode 0 only allow exact uniform symmetrisation, or a fractional
    # correction on a path. The degree slack 2/n absorbs rounding.
    src=max(t,key=t.get)
    for j in range(2):
        R.shuffle(rng)
        t[src]-=theta//3
        t[edges(rng)]+=theta//3
    return t

def series(R,sizes):
    # Blocks share one articulation, forcing a block-cut path in the heavy graph.
    n=sum(sizes)-len(sizes)+1
    p=Counter()
    for _ in range(8):
        L=[];a=0
        for j,k in enumerate(sizes):
            b=a+k-1
            middle=list(range(a+(j!=0),b+(j==len(sizes)-1)))
            R.shuffle(middle)
            L+=middle
            if j<len(sizes)-1:L+=[b]
            a=b
        assert sorted(L)==list(range(n))
        p[edges(L)]+=D//16
    for j in range(3):
        L=list(range(n));R.shuffle(L)
        p[edges(L)]+=theta
    p[edges(range(n))]+=D-sum(p.values())
    return n,p

def weak_pair(st):
    # Five inner vertices + exterior 5. The proper function is imbalance,
    # signs alternate.  Every tour below is a union of two feasible matchings.
    raw={edges([0,1,2,3,4]):D-theta,
         edges([0,3,2,1,4]):theta//2,edges([2,3,0,1,4]):theta//2}
    T=frozenset([(0,1),(1,2),(1,4),(2,3)])
    prob={edges([0,1,2,3,4]):D-2*theta,T:theta,
          frozenset([(0,3),(1,2),(2,3),(3,4)]):theta//2,
          frozenset([(0,1),(0,3),(2,3),(3,4)]):theta//2}
    assert table(5,raw)==table(5,prob)
    y=full(5,table(5,raw))
    assert all((a-b)%2 for (a,b),v in y.items() if v)
    A={0,1,2};B={4}
    r=lambda U:sum(z for (i,j),z in y.items() if (i in U)!=(j in U))
    bad=lambda U:bool(sum((-1)**i for i in U))
    assert all(bad(z) for z in (A,B,A|B))
    assert r(A)==2*D+2*theta and r(B)==2*D
    assert y[1,4]==theta
    assert all(nx.is_connected(graph(5,t).subgraph(A)) for t,w in prob.items() if w>=theta)
    assert r(A)+r(B)-y[1,4]>=4*D
    checks(5,prob,st)
    st['weak_pair_example']+=1

def weak_siblings(st):
    # Eight vertices: the incompatible edge survives all common-block
    # refinements after making A and X into two children. The demand is
    # nonzero signed imbalance. All original tours alternate + and -.
    def path(s):return edges([int(i) for i in s])
    def tree(s):return frozenset(pair(int(u),int(v)) for u,v in s.split())
    # Multiply every capacity and probability numerator by 3 for this example.
    paths=['0123654','0125634','0365214','2365014','2145630','2143650']
    scaled={path(s):w for s,w in zip(paths,[3*D-9*theta,3*theta,theta,2*theta,theta,2*theta])}
    a,b=path(paths[0]),path(paths[1])
    high=[a,a-{(4,5)}|{(1,4)},b-{(2,5)}|{(1,4)}]
    discarded=[tree(s) for s in ('03 36 65 52 21 54','23 36 65 50 01 54','21 43 36 65 50 25')]
    terms={t:w for t,w in zip(high+discarded,[3*D-12*theta,3*theta,3*theta]+[2*theta]*3)}
    assert table(7,terms)==table(7,scaled)
    w=table(7,scaled)
    for v in range(7):
        w[v,7]=6*D-sum(z for (i,j),z in w.items() if (v in (i,j)) and j!=7)
    assert all((i-j)%2 for (i,j),z in w.items() if z)
    cut=lambda Q:sum(z for (i,j),z in w.items() if (i in Q)!=(j in Q))
    A={0,1,2};X={3,5,6};B={4}
    pieces=(A,X,B)
    for Y in pieces:
        assert all(nx.is_connected(graph(7,t).subgraph(Y)) for t in high)
    for Y,Z in combinations(pieces,2):
        assert not all(nx.is_connected(graph(7,t).subgraph(Y|Z)) for t in high)
    assert all(sum((-1)**v for v in L)!=0 for L in (A,B,A|B))
    assert cut(A)==6*D+12*theta and cut(B)==6*D
    assert w[1,4]==6*theta and any((1,4) in t for t in high)
    st['weak_sibling_example']+=1

def run(quick):
    R=Random(98140327);st=Counter()
    weak_pair(st)
    weak_siblings(st)
    for i in range(24 if quick else 360):
        n=R.randrange(4,12)
        checks(n,cycle_mix(R,n,i%4),st)
    for i in range(6 if quick else 40):
        z=[R.randrange(2,8) for _ in range(R.randrange(3,6))]
        if i%2==0:z[1]=R.randrange(22,27)
        n,p=series(R,z)
        checks(n,p,st)
    assert st['large_block'] and st['articulation_sides'] and st['discarded_trees']
    for k in sorted(st):print(f'{k}={st[k]}')

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--quick',action='store_true')
    run(p.parse_args().quick)

