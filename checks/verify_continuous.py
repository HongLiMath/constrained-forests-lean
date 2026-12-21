"""Check the moving fundamental cuts, chord arguments and two-ended switches.
Not a solver: exact integer capacities, deliberately coarse test thresholds.
Each random instance has a binary hierarchy with a root zone. Some extra
tours ignore the hierarchy, so boundary loads need not be exactly 2.
"""
from collections import defaultdict, Counter
from itertools import combinations, product
from random import Random
R = Random(319392)
S = Counter()
d, beta, eta, tau, tiny = 30000, 2500, 160000, 10000, 600
den = 10**6
def bit(a): return 1<<a
def inside(x,U): return x & U == x
def hit(z,U): return bool(z[0]&U) != bool(z[1]&U)
def span(z,U): return (z[0]|z[1]) & U == (z[0]|z[1])
def components(T,U):
    rest = U
    pieces=[]
    while rest:
        a = rest & -rest
        while True:
            b=a
            for z in T:
                if hit(z,a) and span(z,U):
                    a |= z[0]|z[1]
            if b==a:break
        pieces.append(a)
        rest ^= a
    return pieces

def make(n,kind):
    kids={}
    par={}
    def tree(v):
        if len(v)==1:return bit(v[0])
        k = 1 if kind==0 else len(v)//2 if kind==1 else R.randint(1,len(v)-1)
        a,b=tree(v[:k]),tree(v[k:])
        kids[a|b]=a,b
        par[a]=par[b]=a|b
        return a|b
    root=tree(list(range(n)))
    a=R.sample(range(n),2*R.randint(1,n//2))
    sign={bit(v):(-1)**j for j,v in enumerate(sorted(a))}
    return kids,par,root,sign

def tours(kids,root,sign,kind,parity,perturb):
    def order(a,base=False):
        if a not in kids:return [a]
        x,y=kids[a]
        if not base and R.randrange(2):x,y=y,x
        return order(x,base)+order(y,base)
    def ok(o):
        m=[sign[a] for a in o if a in sign]
        return parity or all(i+j==0 for i,j in zip(m,m[1:]+m[:1]))
    base=order(root,True)
    pool=[base]
    for k in range(25):
        o=order(root)
        if ok(o):pool.append(o)
    weights=Counter()
    def add(o,amount):
        for x,y in zip(o,o[1:]+o[:1]):
            weights[tuple(sorted((x,y)))]+=amount
    extra=0
    if perturb:
        o=base.copy()
        R.shuffle(o)
        if ok(o):
            extra=R.randint(1,5)
            add(o,extra)
    total=extra
    for j in range(R.randint(0,4)):
        q=R.choice([1,69,190,270,700,1000,1600])
        total+=q
        add(R.choice(pool),q)
    rest=den-total
    n=R.choice([1,2,3,4,5])
    for k in range(n-1):
        add(R.choice(pool),rest//n)
    add(base,rest-(n-1)*(rest//n))
    labels=list(kids)
    owner={}
    G=defaultdict(list)
    for z in weights:
        x=next(a for a in labels if span(z,a))
        owner[z]=x
        G[x].append(z)
    m={i:sum(weights[z] for z in g) for i,g in G.items()}
    for i in kids:
        assert abs(m[i]-(1+(i==root))*den)<500
    S['perturbed']+=int(extra>0)
    S['nonunit']+=sum(m[i]!=den for i in G if i!=root)
    return weights,G,m

def nested_instance():
    # Two adjacencies around every reversible interval, plus a final root.
    # P and H are distinct even for the outermost reversible interval.
    kids={}
    par={}
    def rec(tree):
        if isinstance(tree,int):return bit(tree)
        a,b=map(rec,tree)
        kids[a|b]=(a,b)
        par[a]=par[b]=a|b
        return a|b
    left=((2,(3,((4,5),6))),7)
    right=((8,(9,((10,11),12))),13)
    root=rec((0,(1,((left,right),14))))
    sign={bit(i):(-1)**j for j,i in enumerate([2,4,5,7,8,10,11,13])}
    w=Counter()
    for i,j,k,h in product(range(2),repeat=4):
        L=[2,3]+[4,5][::1-2*i]+[6,7]
        Q=[8,9]+[10,11][::1-2*j]+[12,13]
        a=[0,1]+L[::1-2*k]+Q[::1-2*h]+[14]
        for u,v in zip(a,a[1:]+a[:1]):
            w[tuple(sorted((bit(u),bit(v))))]+=den//16
    G=defaultdict(list)
    for z in w:
        G[next(i for i in kids if span(z,i))].append(z)
    m={i:sum(w[z] for z in g) for i,g in G.items()}
    return kids,par,root,sign,w,G,m

def check(n,kind,parity,perturb):
    if kind==3:
        kids,par,root,sign,w,G,m=nested_instance()
        S['targeted']+=1
    else:
        kids,par,root,sign=make(n,kind)
        w,G,m=tours(kids,root,sign,kind,parity,perturb)
    mod=2 if parity else R.choice([3,5,100])
    def f(a):return bool(sum(t for v,t in sign.items() if a&v)%mod)
    def cap(g):return sum(w[z] for z in g)
    def ext(a):return cap(z for z in w if hit(z,a))
    def mass(i,a):return cap(z for z in G[i] if hit(z,a))
    assert not f(root)
    T={i:R.choices(g,weights=[w[z] for z in g])[0] if R.randrange(3) else R.choice(g)
       for i,g in G.items()}
    ordinary=[i for i in kids if i!=root]
    cut={}
    path={}
    values={}
    clean={}
    middle={}
    split={}
    exterior={}
    for a in kids:
        t=[i for i in T if inside(i,a)]
        cuts={}
        for i in t:
            if i==root:continue
            X,Y=components([T[k] for k in t if i!=k],a)
            b=cap(z for z in w if span(z,a) and hit(z,X))-m[i]
            assert b>=0 and (a==i or values[i,next(c for c in kids[a] if inside(i,c))]<=b)
            if a==root:assert b>=den-500
            values[i,a]=b
            cut[i,a]=X,Y
            if b>d or a==root:continue
            assert min(ext(X),ext(Y))>=2*den
            for p in (X,Y):
                outside=cap(z for z in w if hit(z,p) and hit(z,a))
                assert den-b-500<=outside<=den+b+1000
            cuts[i]=X
            S['small']+=1
            j=par[a]
            if j!=root:
                u=min(mass(j,X),mass(j,Y))
                split[i,a]=u
        if a==root:continue
        if not cuts:
            clean[a]=True
            middle[a]=0
            continue
        masks=[x for i,x in cuts.items()]+[a^x for x in cuts.values()]
        mins=[x for x in masks if not any(y!=x and inside(y,x) for y in masks)]
        assert len(mins)==2
        mid=a^(mins[0]|mins[1])
        assert cap(z for z in w if hit(z,mid) and hit(z,a))<=2*d+1200
        middle[a]=mid
        clean[a]=not any(hit(z,mid) and hit(z,a) for z in T.values())
        path[a]=list(cuts)
        j=par[a]
        if j!=root:
            small=[x for x in masks if mass(j,x)<=tiny]
            assert all(inside(p,q) or inside(q,p) for p,q in combinations(small,2))
            S['tiny_sides']+=len(small)
        for p,q,r in combinations(cuts.values(),3):
            assert not (f(p^q) and f(p^r) and f(q^r))
            S['triple']+=1
        if clean[a]:
            for i,j in combinations(cuts,2):
                # The global symmetric difference can only add the complement.
                xi=components([z for g,z in T.items() if g!=i],root)[0]
                xj=components([z for g,z in T.items() if g!=j],root)[0]
                assert (xi^xj) in (cuts[i]^cuts[j], root^cuts[i]^cuts[j])
                S['cleandiff']+=1

    # Collect two inexpensive witnesses at each end of every locally flexible group.
    chords=[]
    eligible=defaultdict(set)
    for a,gaps in path.items():
        j=par[a]
        if j==root or not all(clean.get(c,True) for c in kids[j]):continue
        want=[i for i in gaps if split[i,a]>=eta]
        if not want:continue
        masks=[x for i in want for x in cut[i,a]]
        wings=[x for x in masks if not any(y!=x and inside(y,x) for y in masks)]
        assert len(wings)==2
        for h in wings:
            z=R.choice([z for z in G[j] if hit(z,h)])
            if z!=T[j]:chords.append(z)
        for i in want:eligible[i].add(j)
    cycle=defaultdict(list)
    for i in eligible:
        x=cut[i,root][0]
        sig=tuple(k for k,z in enumerate(chords) if hit(z,x))
        assert sig
        cycle[sig].append(i)
    for sig,ids in cycle.items():
        colors=[]
        for i in ids:
            x=cut[i,root][0]
            if all(f(x^y) for y in colors):colors.append(x)
        assert len(colors)<=5
        S['chordclass']+=1
        S['candidates']+=len(ids)
        S['multiclass']+=int(len(ids)>1)

    # First substantial step, requiring that a is still small there.
    byA=defaultdict(list)
    easy=[]
    for i in ordinary:
        a=i
        while a!=root:
            if values[i,a]>=beta or par[a]==root:break
            u=split[i,a]
            if u>=eta:
                X,Y=cut[i,a]
                if not f(X) or not f(Y):
                    D=X if not f(X) else Y
                    if not any(hit(z,D) and hit(z,a) for z in T.values()):
                        assert not f(cut[i,root][0])
                        easy.append(i)
                else:
                    assert not f(a)
                    byA[a].append(i)
                break
            a=par[a]
    assert all(not f(x) for x in components([z for i,z in T.items() if i not in easy],root))
    S['easy']+=len(easy)
    arms={}
    ends={}
    for A,ids in byA.items():
        for i,j in combinations(ids,2):
            assert not f(cut[i,A][0]^cut[j,A][0])
        masks=[x for i in ids for x in cut[i,A]]
        W=[x for x in masks if not any(y!=x and inside(y,x) for y in masks)]
        assert len(W)==2
        p=par[A]
        h=[j for j in G if j!=p and mass(j,A)>=den-tau]
        if not h or h[0]==root:continue
        assert len(h)==1
        h=h[0]
        assert all(mass(j,x)>=eta//2 for x in W for j in (p,h))
        assert all(ext(x)<=2*den+2*beta+2000 for x in W)
        arms[A]=(p,h)
        ends[A]=W
    for a,b in combinations(arms,2):
        if not a&b:continue
        if inside(a,b):a,b=b,a
        assert set(arms[a]).isdisjoint(arms[b])
        assert all(not inside(i,b) for i in byA[a])
        S['nested']+=1
    keep={A:tuple(js) for A,js in arms.items()
          if {j for j,z in T.items() if hit(z,A)}==set(js)
          and all(any(hit(T[j],x) for x in ends[A]) for j in js)}
    plan={}
    lookup=defaultdict(list)
    for A,(p,h) in keep.items():
        lookup[p].append(A)
        lookup[h].append(A)
    for j,pair in lookup.items():
        assert len(pair)<=2
        def tip(A,z):
            return next((l for l,x in enumerate(ends[A]) if hit(z,x)),None)
        def other(A):
            return next(k for k in keep[A] if k!=j)
        zchange={}
        if len(pair)==1:
            A=pair[0]
            k=other(A)
            t=tip(A,T[k])
            zchange[j]=R.choice([z for z in G[j] if tip(A,z)==t])
            extra=R.choice([z for z in G[j] if tip(A,z)==1-t])
            S['one']+=1
        else:
            A,D=pair
            assert not A&D and other(A)!=other(D)
            cells=defaultdict(list)
            for z in G[j]:
                key=tuple(tip(a,z) for a in pair)
                if None not in key:cells[key].append(z)
            row=R.choice([key for key in product(range(2),repeat=2)
                     if cap(cells[key])>=eta//10 and cap(cells[tuple(1-t for t in key)])>=eta//10])
            zchange[j]=R.choice(cells[row])
            extra=R.choice(cells[tuple(1-t for t in row)])
            for a,b in zip(pair,row):
                k=other(a)
                zchange[k]=R.choice([z for z in G[k] if tip(a,z)==b])
            for i,k in product(byA[A],byA[D]):
                ax=next(x for x in cut[i,A] if hit(extra,x))
                dx=next(x for x in cut[k,D] if hit(extra,x))
                assert not f(ax|dx)
                S['pairable']+=1
            S['two']+=1
        use=set().union(*(keep[a] for a in pair))
        plan[j]=(use,zchange,extra)
    # Try disjoint plans and subsets of their proposed removals.
    for t in range(5):
        order=list(plan)
        R.shuffle(order)
        acts={}
        seen=set()
        for j in order:
            use,change,extra=plan[j]
            if use&seen or (t>0 and R.randrange(4)==0):continue
            acts[j]=tuple(change.values())+(extra,)
            seen.update(use)
        removed=set()
        base=dict(T)
        more=[]
        credited=[]
        for j in acts:
            base.update(plan[j][1])
            more.append(plan[j][2])
            for A in lookup[j]:
                for i in byA[A]:
                    if t>0 and R.randrange(4)==0:continue
                    x=cut[i,A][0]
                    if any(i in plan[g][0] or any(hit(z,A) or (span(z,A) and hit(z,x)) for z in vv)
                       for g,vv in acts.items() if g!=j):
                        S['cancelled']+=1
                        continue
                    assert i not in removed
                    removed.add(i)
                    credited.append((i,A))
        for i,A in credited:
            local=components([z for k,z in base.items() if k!=i],A)
            assert set(local)==set(cut[i,A])
        result=components([z for k,z in base.items() if k not in removed]+more,root)
        assert all(not f(x) for x in result),(A,root,arms,byA,acts,T,removed,result)
        S['joint_ops']+=int(len(acts)>1)
        S['deleted']+=len(removed)
        S['multiple']+=int(len(removed)>1)
    S['cases']+=1
    S['signed']+=int(not parity)

for i in range(1200):
    check(R.randint(6,22),i%3,i%4!=0,i%5!=0)
for _ in range(64):check(15,3,True,False)
print(dict(S))

