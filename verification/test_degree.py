"""Compare the degree subroutine with exhaustive coloring on connected
simple graphs through six vertices. Add purpose-built block trees.
"""
from pathlib import Path
from collections import Counter
import random
import uniform as D

r=random.Random(127739)
tallies=Counter()
status=Counter()

def brute(G,L,M):
    assigned={}
    def search():
        if len(assigned)==len(G):
            return True
        size,u,S=min((len(T),v,T) for v in range(len(G)) if v not in assigned
                     for T in (set(L[v])-{M[w,v].get(assigned[w]) for w in G[v]
                                            if w in assigned},))
        for a in sorted(S):
            assigned[u]=a
            if search():return True
            del assigned[u]
        return False
    return search()


def check(G,L,M,expected=None):
    agree=brute(G,L,M)
    D.require(expected is None or agree==expected,"bad fixture")
    sol=D.degree_color(G,M,set(range(len(G))),L,tallies)
    status[agree]+=1
    D.require(agree==(sol is not None),("status",G,L,M))
    if sol is not None:
        D.require(all(sol[u] in L[u] for u in range(len(G))),"out of list")
        D.require(all(M[u,v].get(sol[u])!=sol[v] for u,v in D.edges(G)),"conflict")


def small():
    inputs=Path(__file__).with_name("tiny.g6").read_text("ascii").splitlines()
    D.require(len(inputs)==143,"expected connected graph list on 1..6 vertices")
    for code in inputs:
        G=D.from_g6(code)
        k=max(map(len,G))+1
        L=[list(range(len(row))) for row in G]
        check(G,L,D.matching_cover(G,k))
        for i in range(48):
            frames={}
            for a,b in D.edges(G):
                A=L[a].copy()
                B=L[b].copy()
                r.shuffle(A)
                r.shuffle(B)
                row=list(zip(A,B))
                if i%3==0 and row and r.random()<.4: row.pop()
                frames[a,b]=row
            M=D.matching_cover(G,k,frames)
            LL=[s.copy() for s in L]
            if i%5==1:
                LL[r.randrange(len(G))].append(k-1)
            check(G,LL,M)


def trees():
    # Three blocks joined at cutvertices. A triangle, a cycle and a bridge.
    # In each block its own local colors form a bad cover.
    for m in range(3,10):
        q=m+3
        cyc=[2]+list(range(3,m+2))
        ring=sorted(tuple(sorted(e)) for e in zip(cyc,cyc[1:]+cyc[:1]))
        E=[(0,1),(0,2),(1,2)]+ring+[(m+1,m+2)]
        G=D.graph(q,E)
        lists=[set() for _ in range(q)]
        frames={}
        for i,uv in enumerate(E):
            u,v=uv
            labels=[0,1] if i<3 else [4] if i==len(E)-1 else [2,3]
            lists[u].update(labels)
            lists[v].update(labels)
            other=labels[::-1] if m%2==0 and i==3 else labels
            frames[uv]=list(zip(labels,other))
        check(G,lists,D.matching_cover(G,5,frames),False)
        for uv in E:
            for j in range(len(frames[uv])):
                f=dict(frames)
                f[uv]=f[uv][:j]+f[uv][j+1:]
                check(G,lists,D.matching_cover(G,5,f),True)

if __name__=="__main__":
    small()
    trees()
    print("exhaustive coloring checks",sum(status.values()))
    print("colorable",status[True],"uncolorable",status[False])
    print("subroutine events",dict(sorted(tallies.items())))
    print("All checks passed.")

