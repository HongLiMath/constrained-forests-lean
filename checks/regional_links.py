"""Selection of short links for a single suppressed merger in the regional construction.

The input tree is the auxiliary tree in that fork, with its actual
attachment vertices, before any deletion. Tests call this routine on
nested forks and on arbitrary sets of marked edges. The routine assumes
nonnegative prices and the existence of the auxiliary tree. It selects
a cover; it does not solve the entire constrained forest problem.
"""
from collections import defaultdict
from itertools import chain
import networkx as nx

def pair(u,v):
    return (u,v) if u<v else (v,u)

def tree_cuts(tree):
    """For an integer-labelled tree return one vertex side per edge."""
    if not tree: return {}
    root=min(tree)
    parent={root:None}
    order=[root]
    for u in order:
        for v in tree[u]:
            if v not in parent:
                parent[v]=u
                order.append(v)
    assert len(order)==len(tree) and tree.number_of_edges()+1==len(tree)
    side={t:{t} for t in tree}
    for u in reversed(order[1:]):
        side[parent[u]].update(side[u])
    return {pair(u,parent[u]):frozenset(side[u]) for u in order[1:]}

def crosses(cut,link):
    u,v=link
    return (u in cut)!=(v in cut)

def chain_segments(tree,marked,anchors):
    """Contract every unmarked edge and split at branch and anchor vertices."""
    if not marked: return [],0
    uf=nx.utils.UnionFind(tree)
    for u,v in tree.edges():
        if pair(u,v) not in marked: uf.union(u,v)
    contracted=nx.Graph()
    for u,v in sorted(marked):
        contracted.add_edge(uf[u],uf[v],original=(u,v))
    stops={u for u in contracted if contracted.degree(u)!=2}
    leaves=sum(contracted.degree(u)==1 for u in contracted)
    stops.update(uf[u] for u in anchors)
    segments=[]
    for left in sorted(stops):
        for mid in sorted(contracted[left]):
            s=[]
            a,b=left,mid
            while True:
                s.append(contracted[a][b]['original'])
                if b in stops: break
                a,b=b,next(x for x in contracted[b] if x!=a)
            if left<b: segments.append(tuple(s))
    assert set(chain.from_iterable(segments))==marked
    assert sum(map(len,segments))==len(marked)
    assert len(segments)<=2*leaves+len(anchors)
    return segments,leaves

def short_cover(tree,kids,marked,crosslinks,inlinks,stats):
    """Cover all marked edges hit by a cross link or an eligible same-child link.

    tree uses terminal numbers. Each kid is a disjoint connected set.
    marked is a set of tree edges, in canonical order. Every endpoint
    of a same-child link has access to at least one cross link.
    Returns selected links and number of segments per child, in order.
    """
    who={v:i for i,kid in enumerate(kids) for v in kid}
    assert len(who)==sum(map(len,kids))==len(tree)
    cuts=tree_cuts(tree)
    assert marked<=cuts.keys()
    anchors=defaultdict(list)
    for a,b in tree.edges():
        i,j=who[a],who[b]
        if i!=j:
            anchors[i].append(a)
            anchors[j].append(b)
    assert sum(map(len,anchors.values()))==2*len(kids)-2
    assert all(who[u]==who[v] for u,v in marked)
    outside=sorted(set(crosslinks))
    inside=sorted(set(inlinks))
    ends=set(chain.from_iterable(outside))
    assert all(who[u]!=who[v] for u,v in outside)
    assert all(who[u]==who[v] and u in ends and v in ends for u,v in inside)
    bought=set()
    sizes=[]
    for i,kid in enumerate(kids):
        segments,leaves=chain_segments(tree.subgraph(kid),
            {(u,v) for u,v in marked if u in kid},anchors[i])
        sizes.append((len(segments),leaves,len(anchors[i])))
        for seg in segments:
            n=len(seg)
            left=(0,None)
            right=(0,None)
            for link in outside:
                yes=[j for j,e in enumerate(seg) if crosses(cuts[e],link)]
                if not yes: continue
                m=len(yes)
                if yes[0]==0:
                    assert yes==list(range(m))
                    if m>left[0]: left=m,link
                else:
                    assert yes==list(range(n-m,n))
                    if m>right[0]: right=m,link
            for length,link in (left,right):
                if length: bought.add(link)
            gap=seg[left[0]:max(left[0],n-right[0])]
            if gap:
                chosen=False
                for link in inside:
                    if any(crosses(cuts[e],link) for e in gap):
                        assert all(crosses(cuts[e],link) for e in gap)
                        if not chosen:
                            bought.add(link)
                            stats['gap_links']+=1
                            stats['long_gap']+=int(len(gap)>1)
                            chosen=True
            stats['segments']+=1
            stats['longest_segment']=max(stats['longest_segment'],n)
    for e in marked:
        if any(crosses(cuts[e],link) for link in chain(outside,inside)):
            assert any(crosses(cuts[e],link) for link in bought)
            stats['marked_edges_hit']+=1
    assert len(bought)<=3*sum(s for s,_,_ in sizes)
    stats['local_forks']+=1
    stats['bought_short']+=len(bought)
    stats['available_short']+=len(inside)+len(outside)
    return bought,sizes

