"""Exact finite checks of the stable-index and short-segment lemmas.

This code operates on fractional endpoint graphs.  It checks only local
conditions and chosen refinements, not the full rounding algorithm.  For
the bounded fixtures, all subset inequalities are checked. No third-party
packages are needed.
"""
from fractions import Fraction as F
from collections import Counter
from random import Random
from itertools import combinations
import argparse

def bits(A):
    while A:
        u=A&-A
        yield u.bit_length()-1
        A-=u

def vertices(A):
    return [1<<u for u in bits(A)]

def blocks(v):
    a=0
    for V in v:
        assert not a&V
        a|=V
    return a

def cut_table(n,y):
    d=[0]*n
    adj=[[] for i in range(n)]
    for (i,j),x in y.items():
        assert i<j and x>=0
        d[i]+=x
        d[j]+=x
        adj[i].append((j,x))
        adj[j].append((i,x))
    q=[0]*(1<<(n-1))
    for S in range(1,len(q)):
        j=(S&-S).bit_length()-1
        q[S]=q[S^(1<<j)]+d[j]-2*sum(x for i,x in adj[j] if S>>i&1)
    return q

def reachable(adj,remain):
    if not remain: return False
    found=remain&-remain
    while True:
        new=(found|fold_or(adj[i] for i in bits(found)))&remain
        if new==found: return found==remain
        found=new

def fold_or(vals):
    x=0
    for v in vals: x|=v
    return x

def spantree(adj,remain):
    start=remain&-remain
    tree=[]
    while start!=remain:
        for i in bits(start):
            fresh=adj[i]&remain&~start
            if fresh:
                j=next(bits(fresh))
                tree.append(tuple(sorted((i,j))))
                start|=1<<j
                break
        else:
            raise AssertionError("not connected")
    return tree

def check_robust(k,K,D,adj_y,sig,aj,st):
    """Integer capacity denominator D.  sig and aj already scaled by D."""
    st['robust_local']+=1
    st['max_robust_k']=max(st['max_robust_k'],k)
    assert k>=3
    v=(1<<k)-1
    adj=[0]*k
    for (i,j),w in adj_y.items():
        assert w<=D+aj-F(sig,2)
        if w*100*K**2>=sig:
            adj[i]|=1<<j
            adj[j]|=1<<i
    assert reachable(adj,v)
    for i in range(k):
        assert reachable(adj,v^(1<<i))
    usable=set()
    for i,j in combinations(range(k),2):
        others=v^(1<<i)^(1<<j)
        if adj[i]>>j&1 and reachable(adj,others):
            usable.add((i,j))
    for u in range(k):
        assert sum(u in pair for pair in usable)>=2
        bad=[]
        for w in range(k):
            if all(u in pair or w in pair for pair in usable):
                bad.append(w)
        if k>=4: assert len(bad)<=1
        if k>=6: assert not bad
        st['usable_vertices']+=1
    # All requested shapes, at most 2K^2. Verify the remaining exact
    # spanning tree polytope inequalities after allocating their mass.
    pres=[]
    for i in range(k):
        tr=spantree(adj,v^(1<<i))
        j=next(bits(adj[i]))
        pres.append(tr+[tuple(sorted((i,j)))])
    for i,j in usable:
        rem=v^(1<<i)^(1<<j)
        p=next(bits(adj[i]&rem))
        pres.append(spantree(adj,rem)+[(i,j),tuple(sorted((i,p)))])
    assert len(pres)<=2*K*K
    base=sum(adj_y.values())
    assert 2*(k-1)*D-aj<=2*base
    z=Counter(e for t in pres for e in t)
    # denominator D*10^6 K^6 * base
    factor=D*10**6*K**6
    residual={(i,j):x*(k-1)*factor-sig*base*z[i,j] for (i,j),x in adj_y.items()}
    den=base*(factor-sig*len(pres))
    assert min(residual.values())>=0 and sum(residual.values())==(k-1)*den
    for S in range(1,v):
        if S.bit_count()<2: continue
        total=sum(residual[i,j] for i,j in combinations(bits(S),2))
        assert total<=(S.bit_count()-1)*den
        st['residual_polytope']+=1

class Local:
    def __init__(self,k,K,R,mode,st):
        self.k=k
        self.n=k+1
        self.K=K
        self.V=(1<<k)-1
        A=1<<(20+2*(K-1).bit_length())
        self.D=D=2**40*A**(2*K)
        self.a=[A**j for j in range(2*K+1)]
        # Convex combinations of spanning cycles.  The last vertex is outside.
        order=list(range(self.n))
        y=Counter()
        budget=D
        if mode==1:
            mix=[D//(k+3)]*(k+1)
        elif mode==0:
            mix=[]
        elif mode==2:
            mix=[D//4]+[R.randint(2,30)*R.choice(self.a[:-1]) for _ in range(3)]
        elif mode==3:
            mix=[R.randint(2,30)*R.choice(self.a[:-1]) for _ in range(R.randrange(1,k))]
        else:
            mix=[2*self.a[(2*i+1)%(2*K)] for i in range(k-1)]
        for j,m in enumerate(mix+[D-sum(mix)]):
            assert m>0
            p=order.copy()
            if j<len(mix):
                if mode==4:
                    p[j],p[j+1]=p[j+1],p[j]
                elif mode==3 and R.random()<.7:
                    i=R.randrange(k)
                    p[i],p[i+1]=p[i+1],p[i]
                else:
                    R.shuffle(p)
            for i,u in enumerate(p):
                y[tuple(sorted((u,p[i-1])))]+=m
            budget-=m
        self.y=y
        assert not budget
        self.q=q=cut_table(self.n,y)
        assert min(q[1:])>=2*D
        assert all(q[S]==2*D for S in vertices(self.V)+[self.V])
        self.states=[]
        nodes={self.V:tuple(vertices(self.V))}
        def reps(children):
            subsets=[0]
            for child in children:
                subsets.extend(x|child for x in subsets.copy())
            return subsets
        for j,t in enumerate(self.a):
            while True:
                move=None
                for U,ch in list(nodes.items()):
                    if len(ch)<3:continue
                    candidates=[x for x in reps(ch) if x and x!=U and x not in ch and q[x]<=2*D+t]
                    if candidates:
                        move=U,min(candidates,key=lambda x:(q[x],x))
                        break
                if move is None: break
                U,V=move
                old=nodes[U]
                nodes[U]=tuple([w for w in old if not w&V]+[V])
                nodes[V]=tuple(w for w in old if w&V)
                st['insertions']+=1
            assert sum(len(ch)-1 for ch in nodes.values())==k-1
            assert all(blocks(ch)==U and len(ch)>=2 and q[U]<=2*D+t for U,ch in nodes.items())
            self.states.append(dict(nodes))
        self.good=set()
        memo=set()
        for j in range(2*K):
            cur=self.states[j]
            if cur!=self.states[j+1]:
                st['changes']+=1
                continue
            st['stable_states']+=1
            self.good.add(j)
            for U,ch in cur.items():
                if len(ch)<=2: continue
                sig=self.a[j+1]
                assert all(q[x]>2*D+sig for x in reps(ch) if x and x!=U and x not in ch)
                if (U,ch) in memo: continue
                memo.add((U,ch))
                adj_y={(a,b):(q[ch[a]]+q[ch[b]]-q[ch[a]|ch[b]])//2
                       for a,b in combinations(range(len(ch)),2)}
                for x in ch:
                    assert q[x]+q[U]-q[U^x]<=2*D-sig+2*self.a[j]
                check_robust(len(ch),K,D,adj_y,sig,self.a[j],st)
        assert len(self.good)>=2*K-k+2
        st['local_inputs']+=1

def glue(parent,child,R,st):
    """Blow up a random parent vertex by another degree-two local network."""
    common=parent.good&child.good
    assert common
    jp=R.choice(sorted(parent.good))
    jc=R.choice(sorted(common))
    st['joint_trials']+=1
    if jp!=jc: st['different_trial']+=1
    D=2*parent.D*child.D
    cut=R.randrange(parent.k)
    y=Counter()
    def shift(i):return i if i<cut else i-1+child.k
    for (i,j),w in parent.y.items():
        if cut not in (i,j):
            y[shift(i),shift(j)]+=2*child.D*w
        else:
            out=shift(i+j-cut)
            for a in range(child.k):
                y[tuple(sorted((out,cut+a)))]+=w*child.y[a,child.k]
    for (i,j),w in child.y.items():
        if j!=child.k:
            y[cut+i,cut+j]+=2*parent.D*w
    n=parent.k+child.k
    def image(S):
        return sum((child.V<<cut) if i==cut else (1<<shift(i)) for i in bits(S))
    if n<=13:
        q=cut_table(n,y)
        assert min(q[1:])>=2*D
        st['global_mincut_checks']+=1
        volume=lambda S:q[S]
    else:
        volume=lambda S:sum(x for (i,j),x in y.items() if ((S>>i)^(S>>j))&1)
    p_tree=parent.states[jp]
    c_tree=child.states[jc]
    oldparent=next(U for U,ch in parent.states[jc].items() if 1<<cut in ch)
    newparent=next(U for U,ch in p_tree.items() if 1<<cut in ch)
    st['different_direct_parent']+=int(oldparent!=newparent)
    all_nodes={}
    for U,ch in p_tree.items():
        assert volume(image(U))==2*child.D*parent.q[U]
        all_nodes[image(U)]=tuple(image(i) for i in ch)
    for U,ch in c_tree.items():
        assert volume(U<<cut)==2*parent.D*child.q[U]
        all_nodes[U<<cut]=tuple(i<<cut for i in ch)
    assert all(blocks(ch)==U and all(node.bit_count()==1 or node in all_nodes for node in ch)
               for U,ch in all_nodes.items())
    assert sum(len(ch)-1 for ch in all_nodes.values())==n-2
    st['lifted_nodes']+=len(all_nodes)
    # Same prices within each refinement; identity for capacities at every node.
    price0,price1=5,3
    lhs=rhs=base=0
    for U,ch in all_nodes.items():
        p=price0 if (U&~(child.V<<cut)) else price1
        assigned=sum(w for (i,j),w in y.items() if U>>i&1 and U>>j&1 and
                       not any(B>>i&1 and B>>j&1 for B in ch))
        assert 2*assigned==sum(volume(a) for a in ch)-volume(U)
        lhs+=assigned*p
        rhs+=p*((len(ch)-1)*D+(sum(volume(a)-2*D for a in ch)-volume(U)+2*D)//2)
        base+=(len(ch)-1)*p
    assert lhs==rhs
    assert base==price0*(parent.k-1)+price1*(child.k-1)

def chain(R,st):
    # Uniform mixture of pair orientations. Extra parallel links can move
    # the cut inside one pair. All amounts below are integers in units 1/D.
    n=R.randint(12,46)
    D=1024
    y=Counter()
    port=[]
    forced=0
    for j in range(n):
        d=not (j<2 or j>=n-2 or forced>=3 or R.random()<0.42)
        forced=(forced+1 if d else 0)
        u,v=2*j,2*j+1
        y[u,v]+=D
        if d:
            port.append(([u,v],[u,v]))
        elif R.random()<.5:
            port.append(([u],[v]))
        else:
            port.append(([v],[u]))
    for j in range(n-1):
        left,right=port[j][1],port[j+1][0]
        for a in left:
            for b in right:y[a,b]+=D//(len(left)*len(right))
        if R.random()<.45:
            y[R.choice(left),R.choice(right)]+=1
    d=Counter()
    for (a,b),w in y.items():
        d[a]+=w
        d[b]+=w
    assert max(d.values())<=2*D+2
    prefix=[]
    for j in range(1,n-1):
        if len(port[j][0])>1: continue
        side=R.randrange(2)
        u=port[j][side][0]
        v=sum(w for (a,b),w in y.items() if u in (a,b) and (a+b-u)//2==j+2*side-1)
        pre=(1<<(2*j+2*side))-1
        if v>D:
            pre^=1<<u
            st['inside_cuts']+=1
        weight=lambda S:sum(x for (i,k),x in y.items() if ((S>>i)^(S>>k))&1)
        assert weight(pre)<=D+2
        if prefix and prefix[-1]==pre:
            st['repeat_cuts']+=1
        else:
            assert not prefix or not prefix[-1]&~pre
            prefix.append(pre)
    for a,b in zip(prefix,prefix[1:]):
        assert 1<=(a^b).bit_count()<=10
        st['largest_subinterval']=max(st['largest_subinterval'],(a^b).bit_count())
    for a,b in combinations(prefix,2):
        assert 2*D<=weight(a^b)<=2*D+4
        st['unions_of_segments']+=1
    st['chains']+=1

def run(quick):
    R=Random(991045)
    st=Counter()
    K=10
    for j in range(12 if quick else 240):
        a=Local(R.randrange(3,K+1),K,R,j%5,st)
        b=Local(R.randrange(3,K+1),K,R,(j+2)%5,st)
        glue(a,b,R,st)
    for j in range(25 if quick else 800): chain(R,st)
    assert st['different_trial'] and st['inside_cuts'] and st['robust_local']
    for k in sorted(st): print(f'{k}={st[k]}')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--quick',action='store_true')
    run(p.parse_args().quick)

