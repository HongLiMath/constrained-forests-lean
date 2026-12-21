"""Check shared chord sampling over all 64 threshold pairs.

All capacities are exact multiples of 2^-1152. The graph is built from
orders of a binary hierarchy, with one root cycle. Nonroot binary groups
use the joint experiment across the 64 threshold sets. No region tables are simulated.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import prod
from random import Random

rng=Random(74928023)
diag=Counter()
BANDS=64
DEN=1<<1152
D=DEN>>(18)
ETA=[DEN>>(20+17*i) for i in range(BANDS)]
BETA=[a//4096 for a in ETA]
SIGMA=F(1,32*BANDS)
assert all(y==x//32 for x,y in zip(BETA,ETA[1:]))
def inside(s,a): return (s&a)==s
def cut(z,s): return bool(z[0]&s)!=bool(z[1]&s)
def build(n,comb,signed):
    assert not (n%2)
    K={}
    parent={}
    def rec(lo,hi):
        if lo+1==hi:return 1<<lo
        s=hi-1 if comb else rng.randrange(lo+1,hi)
        a,b=rec(lo,s),rec(s,hi)
        K[a|b]=(a,b)
        parent[a]=parent[b]=a|b
        return a|b
    P=rec(0,n)
    base=[1<<i for i in range(n)]
    alt=[]
    for a in K:
        if a==P or (signed and a.bit_count()%2==0):continue
        col=base[:]
        ids=[i for i,t in enumerate(col) if t&a]
        col[ids[0]:ids[-1]+1]=reversed(col[ids[0]:ids[-1]+1])
        if comb:
            i=a.bit_count()-2
            j=max(0,BANDS-1-i)
            w=BETA[j] if i%3==0 else ETA[j]//128
        else:
            j=rng.randrange(BANDS)
            w=rng.choice([BETA[j]//32,BETA[j],ETA[j]//8,ETA[j]//2,ETA[j],1])
        if signed:
            assert all((x.bit_length()+y.bit_length())%2==1 for x,y in zip(col,col[1:]+col[:1]))
        alt.append((col,w))
    rem=DEN-sum(t for _,t in alt)
    assert rem>DEN//2
    weight=Counter()
    groups=defaultdict(list)
    for seq,t in [(base,rem)]+alt:
        for x,y in zip(seq,seq[1:]+seq[:1]):
            weight[tuple(sorted((x,y)))]+=t
    for z in weight:
        k=next(k for k in K if inside(z[0]|z[1],k))
        groups[k].append(z)
    for k in K:assert sum(weight[z] for z in groups[k])==DEN*(1+(k==P))
    T={k:g[0] if comb or rng.randrange(10)>0 else rng.choice(g) for k,g in groups.items()}
    assert len(T)==n-1
    level={k:(100 if comb else k.bit_count()) for k in K}
    def val(q):
        if signed:return bool(sum((-1)**i for i in range(n) if q>>i&1))
        return q.bit_count()%2
    return K,parent,P,weight,groups,T,level,val

def sides(K,T,e,a):
    l,_=K[e]
    while True:
        old=l
        for h,z in T.items():
            if h!=e and inside(h,a) and cut(z,l):
                l|=z[0]|z[1]
        if l==old:return l,a^l

def measure(n,comb=False,signed=False):
    K,parent,P,weight,G,T,price,f=build(n,comb,signed)
    groups=list(K)[:-1]
    assert P not in groups
    # local mask splits, incremental masses, and clean events
    pair={}
    extra={}
    clean={}
    for a in K:
        gaps=[]
        for e in groups:
            if not inside(e,a):continue
            l,r=pair[e,a]=sides(K,T,e,a)
            v=extra[e,a]=sum(t for z,t in weight.items() if inside(z[0]|z[1],a) and cut(z,l))-DEN
            assert v>=0
            if a!=P and v<=D:gaps.append((l,r))
        if not gaps:
            clean[a]=True
            continue
        wings=sum((list(x) for x in gaps),[])
        tips=[x for x in wings if not any(y!=x and inside(y,x) for y in wings)]
        assert len(tips)==2
        mid=a^tips[0]^tips[1]
        clean[a]=not any(cut(z,a) and cut(z,mid) for z in T.values())
    # event[ (fork,child) ][edge] = (smaller side mask, unnormalized mass)
    event=defaultdict(dict)
    credits=defaultdict(Counter)
    for e in groups:
        a=e
        records=[]
        while parent[a]!=P:
            b=parent[a]
            l,r=pair[e,a]
            vals=[sum(weight[z] for z in G[b] if cut(z,q)) for q in (l,r)]
            assert sum(vals)==DEN
            u,x=min(zip(vals,(l,r)))
            miss=cut(T[b],x)
            nxt=extra[e,a]+(DEN-u if miss else u)
            assert nxt==extra[e,b]
            if extra[e,a]>=BETA[0]:break
            records.append((a,b,u,x,miss))
            a=b
        for eta,beta in zip(ETA,BETA):
            total=0
            for a,b,u,x,miss in records:
                assert total==extra[e,a] and total<beta
                if u>=eta:break
                if miss:
                    diag['deviation_stops']+=1
                    break
                t=min(u,beta-total)
                total+=t
                if t and clean[b]:
                    assert extra[e,b]<D
                    key=b,a
                    event[key][e]=(x,u)
                    credits[key][e]+=F(t,beta)
                    diag['positive_records']+=1
                if total==beta:break
    for e in groups: assert sum(c[e] for c in credits.values())<=BANDS
    excess={z:rng.randrange(4) for z in weight}
    draws=[]
    hit_by=defaultdict(list)
    charge=F(0)
    for (b,a),src in event.items():
        cnt=credits[b,a]
        chain=sorted([x for x,u in src.values()],key=int.bit_count)
        assert all(inside(x,y) for x,y in zip(chain,chain[1:]))
        order=sorted(G[b],key=lambda z:-sum(cut(z,s) for s in chain))
        mass=F(25*BETA[-1],48)
        options=[]
        for z in order:
            use=min(weight[z],mass)
            if use<=0:break
            mass-=use
            mu=2*SIGMA*use/BETA[-1]
            got=frozenset(e for e,(x,u) in src.items() if cut(z,x))
            assert all(cut(z,pair[e,P][0]) for e in got)
            options.append((mu,z,got,price[b]+excess[z]))
            charge+=mu*(price[b]+excess[z])
        none=1-sum(row[0] for row in options)
        assert none>=1-SIGMA*F(25,24)
        options.append((none,None,frozenset(),0))
        for e,(x,u) in src.items():
            p=sum(row[0] for row in options if e in row[2])
            assert p==SIGMA*min(F(25,24),F(2*u,BETA[-1]))
            assert p>=SIGMA*cnt[e]
            hit_by[e].append((len(draws),p))
            diag['weighted_group_checks']+=1
            diag['max_multiscale_weight']=max(diag['max_multiscale_weight'],cnt[e])
            diag['nonunit_credit']+=int(cnt[e]!=1)
        diag['largest_nested_family']=max(diag['largest_nested_family'],len(src))
        draws.append(options)
    cap_charge=sum(F(weight[z],DEN)*excess[z] for k in groups for z in G[k])
    assert charge<=SIGMA*(F(25,12)*sum(price[k] for k in groups)+4*DEN*cap_charge/BETA[-1])
    unhit={}
    wanted={}
    for e,cand in hit_by.items():
        unhit[e]=prod(1-p for _,p in cand)
        wanted[e]=sum(c[e] for c in credits.values())
        assert 1-unhit[e]>=F(63,64)*SIGMA*wanted[e]
        diag['max_combined_credit']=max(wanted[e],diag['max_combined_credit'])
        diag['distinct_group_pairs']+=len(cand)
    # Exact conditional expectations. Subtracting costs does not count a
    # successful hit twice even when several drawn chords cover this edge.
    objective=sum(F(price[e],6)*(1-p) for e,p in unhit.items())-charge
    cs=[]
    for k,choices in enumerate(draws):
        future={}
        for e in hit_by:
            m=next((p for j,p in hit_by[e] if j==k),0)
            if m:future[e]=unhit[e]/(1-m)
        def score(opt):
            return sum(F(price[e],6)*future[e] for e in opt[2])-opt[3]
        opt=max(choices,key=score)
        for e,p in future.items():unhit[e]=0 if e in opt[2] else p
        if opt[1] is not None:cs.append(opt)
    got=set().union(*(item[2] for item in cs))
    assert all((p==0)==(e in got) for e,p in unhit.items())
    saving=sum(F(price[e],6) for e in got)-sum(row[3] for row in cs)
    assert saving>=objective
    diag['positive_savings']+=int(saving>0)
    # For small instances force every eligible chord, and for others test
    # subsets as well as the actual deterministic solution.
    allopt=[row for options in draws for row in options if row[1] is not None]
    for chosen in [allopt,cs,[x for x in allopt if rng.randrange(2)]]:
        sig=defaultdict(list)
        for e in set().union(*(row[2] for row in chosen)):
            mark=tuple(i for i,row in enumerate(chosen) if cut(row[1],pair[e,P][0]))
            assert mark
            sig[mark].append(e)
        for edges in sig.values():
            colors=[]
            for e in edges:
                x=pair[e,P][0]
                if all(f(x^q) for q in colors):colors.append(x)
            assert len(colors)<=2
            diag['color_classes']+=1
            diag['two_colors']+=int(len(colors)==2)
    diag['trees']+=1

def main(quick):
    measure(72,True,False)
    measure(72,True,True)
    for _ in range(22 if quick else 370):
        measure(2*rng.randint(4,12),False,bool(rng.randrange(2)))
    assert diag['positive_savings']>0 and diag['max_combined_credit']>40
    for a,b in sorted(diag.items()):
        print(f'{a}={str(b) if not isinstance(b,F) else round(float(b),6)}')
if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--quick',action='store_true')
    main(ap.parse_args().quick)

