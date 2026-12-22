"""Check the extension step on smaller induced graphs of minimum degree k.

Every tested graph is certified by split-network max flows. For extension
we use random slot assignments on the rest of the graph. They need not
be proper there, since the extension proof uses only the restrictions
these slots impose on the vertices being added.
"""
from itertools import combinations, permutations, product
from collections import Counter
from random import Random
from pathlib import Path
import uniform as D

rng=Random(223357)
stats=Counter()
counts=Counter()


def modules(k):
    """Replace k corners of K_(k+1) by cones minus a low vertex.
    Each new module uses k exit edges. Vertex 0 sees the k apices.
    """
    m=k+1 if k%2 else 2*k-2
    inside=range(1,m)
    # A cone on K_(k+1) minus a perfect matching (odd k), or on
    # a balanced complete bipartite graph with sides of size k-1.
    if k%2:
        linked=lambda a,b:(a^1)!=b
    else:
        linked=lambda a,b:(a<k-1)!=(b<k-1)
    ports=[j for j in inside if linked(0,j)]
    assert len(ports)==k-1
    def idx(i,v):
        return 1+i*m+v
    E=[]
    for i in range(k):
        E.append((0,idx(i,0)))
        for a in inside:
            E.append((idx(i,0),idx(i,a)))
        for a,b in combinations(inside,2):
            if linked(a,b): E.append((idx(i,a),idx(i,b)))
    for i,j in combinations(range(k),2):
        E.append((idx(i,ports[j-1]),idx(j,ports[i])))
    return D.graph(1+k*m,E)


def exercise(G,k,W,N):
    H={u for u in W if len(G[u])>k}
    assert len(H)>=2 and min(len(G[u]&W) for u in W)>=k
    cuts=[D.mixed_cut(G,u,v) for u,v in permutations(H,2)]
    order,A,S,B=min(cuts,key=lambda t:(t[0],len(t[1]),len(t[2])))
    assert order==k and len(H&A)==1 and not H&S
    x=min(H&A)
    R=(W&(A|S))-{x}
    rest=W&B
    assert R and rest
    assert all(len(G[u])==k and G[u]<=W for u in R)
    assert k-1<=sum(bool(G[u]&rest) for u in R)<=k-len(G[x]&rest)
    if W!=set(range(len(G))):
        counts['proper_core']+=1
    if len(G[x]&W)==k:
        counts['terminal_degree_drop']+=1
    for it in range(N):
        if it:
            M=D.matching_cover(G,k,{e:list(enumerate(rng.sample(range(k),k))) for e in D.edges(G)})
        else:
            M=D.matching_cover(G,k)
        assignments=(product(range(k),repeat=len(rest)) if len(rest)<=4 and it<=2
                     else [tuple(rng.randrange(k) for _ in rest)])
        for values in assignments:
            old=dict(zip(sorted(rest),values))
            new=D.extend(G,M,k,R,x,old,stats)
            assert set(new)==R|{x}
            sol={**new,**old}
            assert all(M[u,v].get(sol[u])!=sol[v] for u in new for v in G[u]&W)
            counts['extensions']+=1
    print("k",k,"n",len(G),"core",len(W),"degree",len(G[x]&W),
          "cut",(len(A),len(S),len(B)),"new vertices",len(R)+1)


if __name__=='__main__':
    for record in ('FFzvo','I?q`qjy|O'):
        G=D.from_g6(record)
        assert D.uniform(G,4)
        exercise(G,4,set(range(len(G))),50)
    for k in (4,5,6,7):
        G=modules(k)
        assert D.uniform(G,k)
        answer=D.solve(G,k,verify=False)
        assert all(answer[u]!=answer[v] for u,v in D.edges(G))
        exercise(G,k,set(range(len(G))),100)
        exercise(G,k,set(range(1,len(G))),100)
    print("extension counts",dict(sorted(counts.items())))
    print("events",dict(sorted(stats.items())))
    print("All checks passed.")

