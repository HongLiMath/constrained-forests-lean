"""Finite tests of the multiscale prices and terminal hierarchy in the paper.

The executable tests use small, deliberately nonasymptotic resolutions.
All metric tests use exact arithmetic. No test here is a proof of a limit.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from random import Random

C=Counter()
def cycle_check(b,k):
    """Check the full infinite geometric sum through all resets by periodicity."""
    L=100*b*k
    T=10*k
    n=L*T+4*L
    s=[2*L-i//T if i<L*T else L//2 for i in range(n)]
    assert L%2==0
    # A[i]=(2**n-1)*sum_{j>=0}2**(s[i+j]-j).
    q=(1<<n)-1
    v=sum(1<<(n-i+s[i]) for i in range(n))
    A=[]
    for i in range(n):
        A.append(v)
        v=(v-(q<<s[i]))<<1
    assert v==A[0]
    # Starting at d=s-18, sum_{l>=d} 2**(1-l+s[i+l]).
    for i in range(L*T):
        d=s[i]-18
        assert d//T>=8*b
        assert i+d<n
        assert s[i+d]<=s[i]-8*b
        assert 2*A[i+d] <= (q<<(20-8*b+d)) + (q >> (2*L-2-d) if d<2*L-2 else q<<(d+2-2*L))
        C['periodic_good_octaves']+=1
    C['periodic_buffer_octaves']+=4*L
    C['schedule_cycles']+=1

def floyd(d):
    for mid in range(len(d)):
        line=d[mid]
        for x in range(len(d)):
            a=d[x][mid]
            if a is None: continue
            row=d[x]
            for y,b in enumerate(line):
                if b is not None and (row[y] is None or row[y]>a+b):
                    row[y]=a+b
    return d

def hierarchy(weights):
    """Build the simultaneous-merge hierarchy of a complete pseudometric."""
    n=len(weights)
    U=set(range(n))
    block=[frozenset([i]) for i in U]
    rec={}
    pair={}
    events={}
    for a,b in combinations(range(n),2):
        events.setdefault(weights[a][b],[]).append((a,b))
    for w,links in sorted(events.items()):
        pre=block[:]
        for u,v in links:
            new=block[u]|block[v]
            for a in new: block[a]=new
        for B in set(block)-set(pre):
            kids=tuple(sorted({pre[a] for a in B},key=min))
            rec[B]=(w,kids)
            for i,j in combinations(range(len(kids)),2):
                for u in kids[i]:
                    for v in kids[j]:
                        pair[min(u,v),max(u,v)]=(B,i,j)
    assert len(pair)==n*(n-1)//2
    return rec,pair

def matrix(n,fn):
    return [[fn(i,j) if i!=j else 0 for j in range(n)] for i in range(n)]

def hierarchy_check(d,buffered,unit=128):
    """Use exact integer levels, taking all intermediate bins as microlevels."""
    n=len(d)
    def label(x):
        a=x.bit_length()-1
        shift=max(0,a-unit.bit_length()+1)
        return ((x>>shift)+1)<<shift
    def fine(x): return (label(x),x if buffered(label(x)) else 0)
    R,RP=hierarchy(matrix(n,lambda i,j:label(d[i][j])))
    S,SP=hierarchy(matrix(n,lambda i,j:fine(d[i][j])))
    had_gap=False
    for (u,v),(B,i,j) in SP.items():
        G,H=S[B][1][i],S[B][1][j]
        D=RP[u,v][0]
        w,kids=R[D]
        assert B<=D and S[B][0][0]==w
        assert not any((G&X) and (H&X) for X in kids)
        I=[X for X in kids if X&G]
        J=[X for X in kids if X&H]
        assert frozenset().union(*I)==G and frozenset().union(*J)==H
        if buffered(w):
            if max(len(I),len(J))>1: C['multi_pair_buffered']+=1
            if max(len(I),len(J))>1: had_gap=True
        else:
            assert I==[G] and J==[H]
            C['ordinary_pairs']+=1
        for U,(p,ch) in R.items():
            if buffered(p): continue
            # A complete-child coloring at a normal fork is monochrome
            # on one side, even for a group owned by a different fork.
            def mono(X):
                return not (X&U) or any(X<=Q for Q in ch)
            assert mono(G) or mono(H)
            C['monochrome_tests']+=1
    return R,had_gap

def graph_check(rng):
    n=rng.randint(4,11)
    m=n+rng.randint(0,5)
    graph={}
    for a in range(1,m):
        graph[rng.randrange(a),a]=rng.randint(2,60)
    for a,b in combinations(range(m),2):
        if rng.randrange(5)==0: graph[a,b]=rng.randint(3,90)
    d=[[None]*m for _ in range(m)]
    for a in range(m): d[a][a]=0
    for (a,b),w in graph.items(): d[a][b]=d[b][a]=w
    floyd(d)
    r=rng.randrange(4)
    R,_=hierarchy_check([row[:n] for row in d[:n]],lambda x:(x.bit_length()+r)%4==1,2)
    prices={w for w,_ in R.values()}
    near=[min(d[a][:n]) for a in range(m)]
    # The formulas below are 16 times the continuous distances.
    def volume(h16):
        return h16+32*sum(max(0,min(h16,2*p)-p) for p in prices)
    ext=[[None]*m for _ in range(m)]
    for a in range(m): ext[a][a]=0
    for (a,b),w in graph.items():
        x,y=near[a],near[b]
        top=8*(w+x+y)
        cost=2*volume(top)-volume(16*x)-volume(16*y)
        assert cost>=16*w
        ext[a][b]=ext[b][a]=cost
        C['integrated_edges']+=1
    floyd(ext)
    for a,b in combinations(range(n),2):
        charge=sum(price for price,ch in R.values() for X in ch if (a in X)!=(b in X))
        assert 16*(charge+d[a][b])<=ext[a][b]
        C['terminal_distances']+=1
    C['weighted_graphs']+=1

def main(quick):
    # 17, 18 and 18 are in the same bin for unit=2.  Fine first
    # combines 0 and 1.  Coarsening them before grouping changes this.
    d=[[0,17,18],[17,0,18],[18,18,0]]
    assert hierarchy_check(d,lambda _:True,2)[1]
    assert not hierarchy_check(d,lambda _:False,2)[1]
    C['old_grouping_counterexample']+=1
    rng=Random(409705)
    cycle_check(4,1)
    if not quick: cycle_check(5,2)
    for _ in range(32 if quick else 520):
        graph_check(rng)
    for a,b in sorted(C.items()): print(f'{a}={b}')

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    main(ap.parse_args().quick)

