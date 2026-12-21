"""Reproducible local tests. No claimed check of an asymptotic constant.

Use --quick for a smoke test. Uses scipy only to propose some fractional
capacities and validates every hypothesis and every conclusion with Fractions.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from collections import Counter
from random import Random
from itertools import combinations
from math import ceil
from port_growth import Trial, Edge, Port, Growth, bits, parts, at, exact_unanchored
from port_geometry import Geometry

def proper(n,nt,R,kind):
    P=(1<<nt)-1
    if kind==0:
        return lambda s: (s&P) not in (0,P)
    if kind==1:
        assert nt%2==0
        return lambda s: (s&P).bit_count()%2==1
    if kind==2:
        labels=[1]*(nt-1)+[1-nt]
        for i in range(nt-1):
            if i%2:
                labels[i]=-1
        labels[-1]=-sum(labels[:-1])
        if labels[-1]==0:
            labels[0]+=1
            labels[-1]-=1
        return lambda s: sum(labels[v] for v in bits(s&P))!=0
    if kind==3:
        perm=list(range(nt))
        R.shuffle(perm)
        demands=[]
        for j in range(0,nt,2):
            u,v=perm[j],perm[(j+1)%nt]
            demands.append((1<<u)|(1<<v))
        return lambda s: any((s&m) not in (0,m) for m in demands)
    # Generate an arbitrary symmetric family closed under disjoint unions.
    for rep in range(50):
        zeros={0,P}
        for _ in range(R.randrange(2,6)):
            m=R.randrange(1,P)
            if 2<=m.bit_count()<=nt-2:
                zeros.update([m,m^P])
        while True:
            last=len(zeros)
            for a,b in combinations(tuple(zeros),2):
                if not a&b:
                    zeros.update([a|b,P^(a|b)])
            if len(zeros)==last:
                break
        if not any(1<<i in zeros for i in range(nt)):
            return lambda s: s&P not in zeros
    raise AssertionError()

def random_trial(R,j,lp=False):
    n=R.randint(3,8)
    nt=R.randint(2,n)
    kind=j%5
    if kind==1 and nt%2:
        nt-=1
    need=proper(n,nt,R,kind)
    lam=F(1,2**R.randrange(2,10))
    d=R.randrange(0,6)
    weights=[R.randrange(1,13) for _ in range(d)]
    r=R.choice((F(1,3),1,2-2*lam,F(3,2),F(1,128)))
    arms=[Port(R.randrange(n),r*F(w,sum(weights))) for w in weights]
    def price():
        return F(R.choice([0,1,2,3,4,8,9,11,27,43,130,200]),2**R.randrange(3))
    if not lp:
        order=list(range(n))
        R.shuffle(order)
        edges=[Edge(v,order[i-1],price(),1) for i,v in enumerate(order)]
        for _ in range(R.randrange(n+1)):
            u,v=R.sample(order,2)
            edges.append(Edge(u,v,price(),F(R.randrange(1,13),12)))
        return Trial(n,edges,arms,need,lam,'cycle')
    from scipy.optimize import linprog
    P=(1<<nt)-1
    pairs=list(combinations(range(n),2))
    c=[price() for _ in pairs]
    objective=[float(w+F(R.randrange(1,100),101)) for w in c]
    lhs,rhs=[],[]
    for S in range(1,(1<<n)-1):
        a=sum((p.y for p in arms if S>>p.v&1),F(0))
        b=a if S&P!=P else 0
        if (S&P) not in (0,P):
            b=max(b,(2 if need(S) else 2-lam)-a)
        if b>0:
            lhs.append([-(((S>>u)^(S>>v))&1) for (u,v) in pairs])
            rhs.append(-float(b))
    result=linprog(objective,A_ub=lhs,b_ub=rhs,bounds=(0,2),method="highs")
    assert result.success
    edges=[Edge(u,v,w,F(float(y)).limit_denominator(10**7))
           for (u,v),w,y in zip(pairs,c,result.x) if y>1e-10]
    while True:
        blocks=parts(n,edges,range(len(edges)))
        if len(blocks)==1:break
        u=next(bits(blocks[0]))
        v=next(bits(blocks[-1]))
        edges.append(Edge(u,v,price(),F(1,1000)))
    trial=Trial(n,edges,arms,need,lam,'lp')
    try:
        trial.check()
    except AssertionError:
        # The solver suggests a support. Only use a feasible rational point.
        edges=[Edge(e.u,e.v,e.c,e.y+F(1,10**6)) for e in edges]
        trial=Trial(n,edges,arms,need,lam,'lp_rounded')
    return trial

def long_chain(k,j,hair=False):
    lam=F(1,2**j)
    by=1-lam
    def f(S):
        return any(((S>>(2*i))&3) in (1,2) for i in range(k))
    edges=[]
    for i in range(2*k-1):
        cost=F((i+2)**2 if i%2 else (i%4+1))
        y=1+lam if i%2==0 else 1
        edges.append(Edge(i,i+1,cost,y))
    n=2*k
    arms=[Port(0,by),Port(n-1,by)]
    if hair:
        # A very expensive terminal-free branch paid almost entirely by
        # residual transport. A near-uniform degree argument cannot bound it.
        edges.extend([Edge(0,n,10**6,by),Edge(n,n+1,1,by),Edge(n-1,n+2,10**5,by)])
        arms=[Port(n,by/2),Port(n+1,by/2),Port(n+2,by)]
        n+=3
    return Trial(n,edges,arms,f,lam,'chain')

def tripod(j):
    lam=F(1,2**j)
    def need(S):
        return any((S>>i)&3 in (1,2) for i in (0,2,4))
    edges=[Edge(i,i+1,i+1,2) for i in (0,2,4)]
    arms=[Port(i,F(1,2)) for i in (0,2,4)]
    edges.extend(Edge(i+1,6,w,F(3,2)) for i,w in [(0,40),(2,60),(4,88)])
    return Trial(7,edges,arms,need,lam,'tripod')

def check_case(z,st,full=True):
    z.check(full)
    st['instances']+=1
    st['type_'+z.name]+=1
    g=Growth(z)
    u,_=g.reverse()
    if full:
        cost,best=exact_unanchored(z)
        assert cost<=z.cost(u)
        st['exhaustive_baselines']+=1
        st['cheaper_than_plain']+=int(cost<z.cost(u))
    else:
        best=u
    b,K,C=g.premium(best)
    st['positive_rebate']+=int(any(bb>aa for aa,bb in zip(g.b0,b)))
    st['zero_budget']+=int(K==0)
    st['positive_residual']+=int(g.S>0)
    for mask in range(1<<len(z.arms)):
        selected=tuple(bits(mask))
        edges=g.expand(selected,best)
        st['exit_sets']+=1
        if len(selected)>=2:
            st['multi_port']+=1
            st['multiple_sites']+=int(len({z.arms[a].v for a in selected})>=2)
    m=Geometry(g)
    st['height_good_levels']+=m.height_tests
    st['positive_height']+=int(m.hmax>0)
    st['distinct_diameter']+=int(m.D>0)
    for delta in [F(1,64),F(1,16),F(1,8)]:
        u,s=m.bands(delta,full=full)
        st['slabs']+=len(s)
        st['split_runs']+=int(len(s)>1)
        st['pruned_runs']+=int(max(m.h)>u)
        st['max_slabs']=max(st['max_slabs'],len(s))
        keep=sum(x['mask'] for x in s)
        assert keep&z.P==z.P
    for C,t in g.C.items():
        frames=[f for f in g.frames if any(A&C for A in f.active)]
        assert sum((x.dt for x in frames),F(0))==t

def run(quick=False):
    R=Random(850987)
    st=Counter()
    for lp in (False,True):
        for j in range((25 if quick else 320)):
            check_case(random_trial(R,j,lp),st)
    for j in (3,5,11):
        check_case(tripod(j),st)
    for k in (2,3,4,5,7,17,31):
        for j in (5,9,14):
            for hair in (False,True):
                z=long_chain(k,j,hair)
                check_case(z,st,full=z.n<=9)
    assert st['split_runs'] and st['pruned_runs'] and st['positive_height'] and st['positive_rebate']
    for key,value in sorted(st.items()):
        print(f'{key}={value}')
    return st

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--quick',action='store_true')
    run(p.parse_args().quick)

