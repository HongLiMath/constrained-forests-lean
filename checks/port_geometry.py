"""Exact residual coordinates for the strip construction.

The returned records concern vertex-induced slabs. As a stronger independent
check, also retain the capacity-length of the clipped stubs. A stub needs no
purchase to connect two original vertices.
"""
from fractions import Fraction as F
from itertools import combinations
from port_growth import bits, paths, crosses, parts, at

def intervals(breakpoints):
    seq=sorted(set(breakpoints))
    return [(a,(a+b)/2,b) for a,b in zip(seq,seq[1:]) if a<b]

def inside(coords,x,below=True):
    return sum(1<<v for v,t in enumerate(coords) if (t<x if below else t>x))

def ratio(t):
    return t if isinstance(t,F) else F(t)

def interval_intersection(q1,q2,h1,h2,left,right,top):
    """The positive-length part of a segment under three strict bounds."""
    lo,hi=F(0),F(1)
    for a,b,r in ((-q1,-q2,-left),(q1,q2,right),(h1,h2,top)):
        if b>a:
            hi=min(hi,(r-a)/(b-a))
        elif b<a:
            lo=max(lo,(r-a)/(b-a))
        elif a>=r:
            return None
    if lo>=hi:
        return None
    return lo,hi

def terminal_bottleneck(vertices,terminals,edges,length):
    k=len(vertices)
    if len(terminals)<=1:
        return F(0)
    n=max(vertices)+1
    index={v:v for v in terminals}
    pairs=[]
    for v in terminals:
        d=paths(n,edges,length,v)[0]
        for u in terminals:
            if u<v:
                assert d[u] is not None
                pairs.append((d[u],v,u))
    def root(v):
        while v!=index[v]:
            v=index[v]
        return v
    need=len(terminals)-1
    for cost,u,v in sorted(pairs):
        a,b=root(u),root(v)
        if a!=b:
            index[b]=a
            need-=1
            if need==0:
                return cost
    raise AssertionError((k,terminals))

class Geometry:
    def __init__(self,g):
        self.g=g
        z=self.z=g.q
        terms=list(bits(z.P))
        D,u,v=max((g.dist[u][v],u,v) for u,v in combinations(terms,2))
        self.D,self.l,self.w=D,u,v
        self.q=q=[(a-b+D)/2 for a,b in zip(g.dist[u],g.dist[v])]
        self.h=h=[(a+b-D)/2 for a,b in zip(g.dist[u],g.dist[v])]
        self.hmax=max(h[v] for v in terms)
        assert min(q)==min(h)==0 and max(q)==D and all(h[v]<=min(q[v],D-q[v]) for v in terms)
        self.defect=F(0)
        for i,e in enumerate(z.edges):
            u,v=e.u,e.v
            loss=g.d[i]-abs(q[u]-q[v])-abs(h[u]-h[v])
            assert loss>=0
            self.defect+=loss*e.y
        self.horizontal=F(0)
        self.vertical=F(0)
        self.profile=[]
        for a,s,b in intervals(q):
            X=inside(q,s)
            p,o=z.p(X),z.a(X)
            assert p>=z.t-z.r/2+abs(o-z.r/2)
            self.horizontal+=(b-a)*(p-z.r/2)
            self.profile.append((a,b,p))
        for a,s,b in intervals(h):
            X=inside(h,s,False)
            p,o=z.p(X),z.a(X)
            assert p>=o
            self.vertical+=(b-a)*(p-o)
        self.slack=sum(a.y*(g.dist[self.l][a.v]+g.dist[self.w][a.v])/2 for a in z.arms)-g.H
        assert self.slack>=0
        assert self.horizontal+self.vertical+self.defect+self.slack==g.S
        assert self.hmax<=300*g.S
        self.height_tests=0
        self.check_height_proof()

    def check_height_proof(self):
        z,q,h,D=self.z,self.q,self.h,self.D
        levels=[F(0),D/2]
        levels+=[t for t in q+h+[D-t for t in q] if 0<t<D/2]
        for a,s,b in intervals(levels):
            A=inside(q,s)
            B=inside(q,D-s,False)
            H=inside(h,s,False)
            C,D1,E=A&H,B&H,H&~(A|B)
            xi=max(z.p(A)-z.r/2,z.p(B)-z.r/2,z.p(H)-z.a(H))
            assert z.a(E)<=2*xi
            def link(S,T):
                return sum(e.y for e in z.edges if
                           ((S>>e.u&1) and (T>>e.v&1)) or ((S>>e.v&1) and (T>>e.u&1)))
            for M,Q in [(A,C),(B,D1)]:
                assert link(Q,M&~H)>=z.a(Q)+link(Q,z.V^M)-2*xi
            assert z.p(E)+z.a(E)<=2*z.a(E)+5*xi<=9*xi
            if xi<=F(1,100):
                assert not (E&z.P) and self.hmax<=s
                self.height_tests+=1

    def bands(self,delta,full=True):
        z,g,q,h=self.z,self.g,self.q,self.h
        delta=F(delta)
        dt=delta*(g.Y if g.Y else F(1))
        floor=self.hmax
        cap=floor+2*g.S/delta+dt
        top=next(u for _,u,_ in intervals([floor,cap]+[t for t in h if floor<t<cap])
                 if z.p(inside(h,u,False))-z.a(inside(h,u,False))<=delta)
        outside=inside(h,top,False)
        assert not (outside&z.P)
        rc=z.r-z.a(outside)+z.p(outside)
        assert rc<=z.r+delta
        # Avoid lines through a corner of a previous horizontal cut.
        avoid=set(q)
        for e in z.edges:
            a,b=e.u,e.v
            if min(h[a],h[b])<top<max(h[a],h[b]):
                avoid.add(q[a]+(top-h[a])*(q[b]-q[a])/(h[b]-h[a]))
        def general(a,b):
            for m in range(2,len(avoid)+4):
                x=a+(b-a)/m
                if x not in avoid:
                    return x
            raise AssertionError()
        def choices(a,b):
            return [(u,v) for u,v,p in self.profile if a<=u<v<=b and p<=z.r/2+delta]
        left=F(-1)
        windows=[]
        for a,s,b in intervals([q[v] for v in bits(z.P)]):
            good=choices(a,b)
            if not good:
                continue
            u,v=good[0]
            t=general(u,min(u+dt/(4*z.P.bit_count()),(u+v)/2))
            windows.append((left,t))
            u,v=good[-1]
            left=general(max(v-dt/(4*z.P.bit_count()),(u+v)/2),v)
        windows.append((left,self.D+1))
        width=sum(min(b,self.D)-max(F(0),a) for a,b in windows)
        assert width<=g.S/delta+dt
        result=[]
        for l,r in windows:
            A=inside(q,l,False)&inside(q,r)&~outside
            assert A&z.P and not z.need(A)
            assert all((C&A) in (0,C) for C in g.final)
            I=R=F(0)
            ext=z.a(A)
            external={v:F(0) for v in bits(A)}
            for a in z.arms:
                if A>>a.v&1:
                    external[a.v]+=a.y
            kept=[]
            for j,e in enumerate(z.edges):
                u,v=e.u,e.v
                clip=interval_intersection(q[u],q[v],h[u],h[v],l,r,top)
                if clip is None:
                    assert not (A>>u&1 or A>>v&1)
                    continue
                start,end=clip
                R+=g.d[j]*e.y*(end-start)
                ext+=e.y*((start>0)+(end<1))
                assert (not start)==bool(A>>u&1) and (end==1)==bool(A>>v&1)
                I+=e.y*((start==0)*g.loads[j][0]+(end==1)*g.loads[j][1])
                if not start and end==1:
                    kept.append(j)
                elif not start:
                    external[u]+=e.y
                elif end==1:
                    external[v]+=e.y
            I+=R
            assert ext<=2+2*z.lam+5*delta
            Y=E=F(0)
            for f in g.frames:
                for S in f.active:
                    if S&A:
                        assert (S&A)==S
                        Y+=f.dt
                        E+=f.dt*(z.p(S)+z.a(S)-2)
            assert I<=2*Y+E+R
            M=max([g.C[c] for c in g.C if c&A]+[F(0)])
            terminals=list(bits(z.P&A))
            physical=[z.edges[i] for i in kept]
            costs=[e.c for e in physical]
            metric=terminal_bottleneck(list(bits(A)),terminals,physical,costs)
            ext_orig=sum(external.values(),F(0))
            I_orig=sum((e.c*e.y for e in physical),F(0))
            R_orig=sum((z.edges[j].y*g.d[j] for j in kept),F(0))
            assert ext_orig==z.p(A)+z.a(A)<=ext
            assert R_orig<=R and I_orig<=I
            assert I_orig<=2*Y+E+R_orig
            if z.t>ext_orig/2:
                assert metric<=R_orig/(z.t-ext_orig/2)+4*M
            if full:
                X=A
                while X:
                    if (X&z.P) and ((A^X)&z.P):
                        p=sum(e.y for e in physical if crosses(X,e))
                        a=sum(external[v] for v in bits(X))
                        assert p+a>=z.t and p>=z.t-ext_orig/2
                    X=(X-1)&A
            result.append(dict(mask=A,external=ext_orig,I=I_orig,R=R_orig,Y=Y,E=E,
                               maxD=M,price=metric,clip_R=R))
        assert sum(v['Y'] for v in result)==g.Y
        assert sum(v['E'] for v in result)==g.E
        totalR=sum(v['clip_R'] for v in result)
        assert totalR<=g.S+width*z.r/2+top*z.r
        assert sum(v['maxD'] for v in result)<=sum(g.C.values(),F(0))
        return top,result

