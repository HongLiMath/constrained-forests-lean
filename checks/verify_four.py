"""Greedy four-terminal packing, or a reachability coloring with low loss.

All prices, capacities, tests of reachability and residuals are integers.
Outer demand checking and the initial physical partition are not simulated.
Each generated sample consists of one directed core with extra undirected
host arcs, and a designated type at each of the individual endpoints.
"""
from collections import Counter
from random import Random
import networkx as nx

stat=Counter()
R=Random(38654267)
p=1000000
cap=1000
def run(iteration):
    N=R.randint(4,9)
    raw=[];H=nx.DiGraph()
    def add(u,v,z):
        assert z>=0
        old=H.get_edge_data(u,v,{}).get('loss',10**20)
        H.add_edge(u,v,loss=min(z,old))
        return (u,v,z)
    ty={};bal={}; links=[]
    mid=set()
    for i in range(N):
        A=(0,i);B=(p,i)
        b=R.choice([1,2,7,50,300,500,1500])
        ty[A]=R.choice([0,0,0,0,1,1,1,2])
        ty[B]=R.choice([0,0,0,0,1,1,1,2])
        bal[A]=bal[B]=b
        path=[A]
        for x in (3,5000,210000,540000,700000,p-10):
            v=(x,R.randrange(1+N//2))
            path.append(v)
            mid.add(v)
            if R.randrange(6)==0:
                w=(x,(v[1]+1)%N);path.extend([w,v]);mid.add(w)
        path.append(B)
        raw.append(([add(a,b0,R.choice([3,5,7,10,30,180,320])) for a,b0 in zip(path,path[1:])],b))
    for i in range(R.randint(0,N)):
        a,b=R.sample(sorted(mid),2)
        d=abs(a[0]-b[0])+R.choice([2,10,80,100,500,1900])
        links.append((add(a,b,d-b[0]+a[0]),add(b,a,d-a[0]+b[0]),R.randint(1,10)))
    G=H.reverse(copy=True)
    distances={a:nx.single_source_dijkstra_path_length(H if a[0]==0 else G,a,weight="loss") for a in ty}
    initial=bal.copy()
    def best(v,left,kind):
        return min(((distances[a][v],a) for a in bal if bal[a]>0 and ty[a]==kind and
                    (a[0]==0)==left and v in distances[a]),default=(10**20,None))
    mass=0
    target=R.randint(100,480)
    while mass<target:
        for v in sorted(mid):
            all4=[best(v,l,t) for l in [True,False] for t in [0,1]]
            if max(d for d,a in all4)>cap:continue
            amt=min([target-mass]+[bal[a] for _,a in all4])
            cost=0
            for loss,a in all4:
                cost+=loss+abs(v[0]-a[0])
                bal[a]-=amt
            assert cost<=2*p+4*cap
            stat['lots']+=1
            mass+=amt
            break
        else:break
    assert all(0<=x<=initial[a] for a,x in bal.items())
    assert sum(initial[a]-bal[a] for a in bal)==4*mass
    stat['tests']+=1
    if mass==target:
        stat['packed']+=1
        return
    disable=sum(initial[a] for a in bal if not bal[a] or ty[a]==2)
    assert disable<=4*mass+sum(initial[a] for a in ty if ty[a]==2)
    dist={v:[best(v,l,t)[0] for l in [True,False] for t in [0,1]] for v in H}
    assert all(max(dist[v])>cap for v in H)
    cuts=sorted({d for v in H for d in dist[v] if cap//2<d<cap}|{cap//2,cap})
    best_cut=None
    def fr(v):return sum(1<<k for k in (0,1) if dist[v][k]<=s)
    def to(v):return sum(1<<k for k in (0,1) if dist[v][k+2]<=s)
    def bad(a,b):return (fr(a)|fr(b))!=fr(b) or (to(a)|to(b))!=to(a)
    def col(v):
        if v in ty:return 1+(v[0]>0) if ty[v]==1 else 0
        u,w=fr(v),to(v)
        if u in (1,2):return int(u==2)
        if w in (1,2):return 2*int(w==2)
        return 0
    all_arcs=[(e,t) for L,t in raw for e in L]+[(e,t) for E,D,t in links for e in (E,D)]
    total=sum(z*t for (a,b,z),t in all_arcs)
    lowest=10**30
    for s in cuts[:-1]:
        fail=sum(t for (a,b,z),t in all_arcs if bad(a,b))
        if fail<lowest:lowest=fail;best_cut=s
    s=best_cut
    assert lowest*cap<=8*total
    turns=0;external=0
    for L,t in raw:
        z=sum(col(a)!=col(b) for a,b,_ in L);k=sum(bad(a,b) for a,b,_ in L)
        a,b=L[0][0],L[-1][1]
        orig=int(col(a)!=col(b))
        if k==0 and min(bal[a],bal[b])>0 and max(ty[a],ty[b])<=1:assert z==orig
        assert z<=4*(k+1)+k+2
        turns+=t*(z-orig)
    for (a,b,_),_,t in links:
        if col(a)!=col(b):
            assert bad(a,b) or bad(b,a)
            external+=t
    assert turns+external<=10*(disable+lowest)
    stat['fail_positive']+=int(lowest>0)
    stat['colorings']+=1
    stat['turn_excess']+=int(turns>0)
    stat['partial_pack']+=int(mass>0)
    stat['two_way']+=len(links)

if __name__=='__main__':
    for i in range(1950):run(i)
    print(stat)

