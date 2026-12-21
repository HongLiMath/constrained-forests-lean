"""Small finite audit of three valid row families and global reconstruction.

Default: all labelled proper functions with no zero singleton through order
five, all spanning subgraphs there, and random larger, mixed-terminal tests.
Use --quick for fewer trials. Exact checks use integers or Fraction.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import product,combinations
from math import lcm
from random import Random
from cf_oracle import (all_rows,gh_check,make_row,partial_families,
                      project,update,grid,dot,contract_all)
from port_growth import Trial,Edge,bits,parts,crosses,exact_unanchored
from verify_premium import proper

def families(n):
    """All Boolean symmetric disjoint-union-closed zero families on n terminals."""
    V=(1<<n)-1
    choices=[i for i in range(1,V//2+1) if 2<=i.bit_count()<=n-2]
    for mask in range(1<<len(choices)):
        zeros={0,V}
        for i in bits(mask):
            A=choices[i]
            zeros.update([A,A^V])
        if all(a&b or a|b in zeros for a,b in combinations(zeros,2)):
            yield frozenset(zeros)

def verify_sides(n,need,st):
    V=(1<<n)-1
    for S in range(1<<n):
        assert need(S)==need(V^S)
        if not need(S):
            R=V^S
            b=R
            while b:
                assert need(b|S)==need(b)
                st['zero_translations']+=1
                b=(b-1)&R

def exact_rows(n,st,R):
    edges=[Edge(i,j,1,1) for i,j in combinations(range(n),2)]
    comps=[parts(n,edges,bits(mask)) for mask in range(1<<len(edges))]
    for zeros in families(n):
        st['families_'+str(n)]+=1
        need=lambda S:S not in zeros
        verify_sides(n,need,st)
        rows=list(all_rows(n,edges,need))
        feasible=[m for m,A in enumerate(comps) if all(c in zeros for c in A)]
        st['graphs_checked']+=len(comps)
        st['feasible_graphs']+=len(feasible)
        cuts=[r for r in rows if r.kind==1]
        assert len(cuts)>0
        supports=[sum(1<<e for e,a in enumerate(r.a) if a) for r in cuts]
        assert feasible==[m for m in range(len(comps)) if all(m&c for c in supports)]
        for row in rows:
            st['distinct_inputs_row_'+str(row.kind)]+=1
            row.recover(edges,n,need)
            masks=[sum(1<<i for i,a in enumerate(row.a) if a==j) for j in range(1,5)]
            a,b,c,d=masks
            assert all((m&a).bit_count()+2*(m&b).bit_count()+
                       3*(m&c).bit_count()+4*(m&d).bit_count()>=row.b for m in feasible)
            st['row_graph_pairs']+=len(feasible)
            if row.kind==3:
                # Compress any number of finer monochromatic segments.
                def coeff(i,j):
                    if i==j: return 0
                    if min(i,j)<0: return 2
                    return 4-int(need(row.blocks[i]|row.blocks[j]))
                for i,j,k in product(range(-1,len(row.blocks)),repeat=3):
                    assert coeff(i,k)<=coeff(i,j)+coeff(j,k)
                    st['triangle_checks']+=1
        for repeat in range(4):
            x=tuple(F(R.randrange(0,17),16) for _ in edges)
            good=all(r.satisfied(x) for r in cuts)
            row=gh_check(n,edges,need,x)
            assert (row is None)==good
            if row is not None:
                assert not row.satisfied(x)
            st['gh_tests']+=1
            if good:
                z=grid(n,edges,x)
                for r in rows:
                    if r.satisfied(x):
                        assert r.satisfied(z)
                        st['grid_rows']+=1

def project_trials(R,st,num):
    for i in range(num):
        n=R.randrange(3,7)
        nt=R.randrange(2,n+1)
        kind=R.choice((0,1,2,3,4))
        if kind==1 and nt%2: nt-=1
        need=proper(n,nt,R,kind)
        verify_sides(n,need,st)
        edges=[Edge(u,v,F(R.randrange(0,19),R.randrange(1,6)),1)
               for u,v in combinations(range(n),2)]
        if i%2:
            edges+=R.sample(edges,min(2,len(edges)))
        c=[e.c for e in edges]
        lam=F(1,32)
        trial=Trial(n,edges,[],need,lam)
        opt,selected=exact_unanchored(trial)
        witness=tuple(F(int(j in selected)) for j in range(len(edges)))
        B=opt*(1+F(R.randrange(0,12),100))
        rows=list(all_rows(n,edges,need))
        R.shuffle(rows)
        eta=F(1,10*R.randrange(2,12))
        source=[F(R.randrange(-20,42),20) for e in edges]
        v=project(source,c,B)
        assert dot(c,v)<=B and all(0<=x<=1 for x in v)
        assert dot([s-w for s,w in zip(source,v)],[x-w for x,w in zip(witness,v)])<=0
        st['initial_projections']+=1
        for j in range(15):
            x=[min(F(1),w*(1+eta)) for w in v]
            row=next((r for r in rows if not r.satisfied(x)),None)
            if row is None:
                break
            st['clip_count']+=int(any(t==1 for t in x))
            st['updates_'+str(row.kind)]+=1
            v=update(v,c,B,eta,row,witness)
        st['max_bits']=max(st['max_bits'],max(t.denominator.bit_length() for t in v))
        if i%5==0:
            x=tuple(F(R.randrange(0,20),20) for e in edges)
            assert (gh_check(n,edges,need,x) is None)==all(r.satisfied(x) for r in rows if r.kind==1)
            st['gh_tests']+=1

def constructed_violation(st):
    # A point satisfying cuts and all triple rows but violating the family row.
    n=5
    need=lambda A:A not in (0,31)
    edges=[Edge(i,j,1,1) for i,j in combinations(range(n),2)]
    x=[F(2,7)]*len(edges)
    rows=list(all_rows(n,edges,need))
    assert all(r.satisfied(x) for r in rows if r.kind!=3)
    r=next(r for r in rows if not r.satisfied(x))
    assert r.kind==3
    z=grid(n,edges,x)
    assert not r.satisfied(z)
    st['third_row_strict']=1
    # A triangle with cuts tight and a violated triple row.
    n=3
    edges=[Edge(i,j,1,1) for i,j in combinations(range(n),2)]
    need=lambda A:A not in (0,7)
    x=[F(1,2)]*len(edges)
    rows=list(all_rows(n,edges,need))
    assert all(r.satisfied(x) for r in rows if r.kind==1)
    assert any(not r.satisfied(x) for r in rows if r.kind==2)
    st['triple_strict']=1
    row=next(r for r in rows if r.kind==2 and not r.satisfied(x))
    update(x,[F(1)]*3,F(2),F(1,50),row,[1,1,0])
    st['updates_2']+=1

def test_contract(R,st,num):
    for i in range(num):
        n=R.randrange(2,9)
        nt=R.randrange(2,n+1)
        kind=i%5
        if kind==1 and nt%2: nt-=1
        need=proper(n,nt,R,kind)
        if i%7==0: verify_sides(n,need,st)
        edges=[Edge(u,v,F(R.randrange(1,35),R.randrange(1,5)),1)
               for u,v in combinations(range(n),2)]
        lam=F(1,2**R.randrange(2,7))
        # Build several integral feasible forests, mix them, and add spare support.
        q=Trial(n,edges,[],need,lam)
        opt,base=exact_unanchored(q)
        count=R.randrange(1,5)
        mixtures=[base]
        for j in range(count-1):
            f=set(range(len(edges)))
            perm=list(f)
            R.shuffle(perm)
            for e in perm:
                if not any(need(A) for A in parts(n,edges,f-{e})):
                    f.remove(e)
            mixtures.append(f)
        x=[min(F(1),F(sum(j in f for f in mixtures),count)+
               (F(R.randrange(1,7),100) if R.random()<0.22 else 0)) for j,e in enumerate(edges)]
        assert gh_check(n,edges,need,x) is None
        st['gh_tests']+=1
        y=[2*w for w in grid(n,edges,x)]
        res,C0,K,I=contract_all(n,edges,need,lam,y,st,i%3==0)
        assert opt<=q.cost(res)<=C0<=K<=I
        st['exact_opt_checks']+=1
        if i%3==0: st['using_local_exact']+=1
    # A terminal pair is processed first. An enclosing terminal group may
    # prefer any number of low-capacity spokes that use the pair as transit.
    for k in range(3,8):
        n=k+2
        need=lambda A:(A&3) not in (0,3) or (A>>2) not in (0,(1<<k)-1)
        edges=[Edge(0,1,1,2)]+[Edge(i%2,i+2,F(1,2),F(1,k)) for i in range(k)]
        edges+=[Edge(i+2,j+2,100,2) for i,j in combinations(range(k),2)]
        for comp in (False,True):
            chosen,C0,K,I=contract_all(n,edges,need,F(1,8),[e.y for e in edges],st,comp)
            assert chosen==set(range(k+1))
            st['spoke_hubs']+=1
    # At least four rounds with disjoint pair demands.
    n=8
    edges=[Edge(i,i+1,1,2) for i in range(0,8,2)]
    edges+=[Edge(i,i+1,11,F(1,9)) for i in range(1,7,2)]
    need=lambda A:any(((A>>i)&3) in (1,2) for i in range(0,8,2))
    chosen,C0,K,I=contract_all(n,edges,need,F(1,8),[e.y for e in edges],st)
    assert len(chosen)==4 and st['max_depth']>=4 and st['actual_3'] and st['different_actual_sites']

def run(quick=False):
    R=Random(913265)
    st=Counter()
    constructed_violation(st)
    for n in range(2,5 if quick else 6): exact_rows(n,st,R)
    project_trials(R,st,24 if quick else 300)
    test_contract(R,st,40 if quick else 650)
    assert all(st['updates_'+str(i)] for i in range(1,4))
    for k in sorted(st):
        print(f'{k}={st[k]}')

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--quick',action='store_true')
    run(p.parse_args().quick)

