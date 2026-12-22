"""Check each graph independently screened by separators.c.

Run python -B audit.py. The optional argument --quick skips the recheck
of all local connectivities by flow. The graph6 data are bundled.
"""
from pathlib import Path
import random,sys
from itertools import combinations,permutations
from collections import Counter
import uniform as D

root=Path(__file__).resolve().parent
r=random.Random(20261222)
require=D.require


def has_large_edge_pair(G,k):
    """Independent edge-cuts by subset enumeration, restricted to high endpoints."""
    n=len(G)
    high=sum(1<<u for u in range(n) if len(G[u])>k)
    if high.bit_count()<2:
        return False
    bits=[sum(1<<v for v in row) for row in G]
    pair={i:high^(1<<i) for i in range(n) if len(G[i])>k}
    size=[0]*(1<<(n-1))
    for S in range(1,len(size)):
        u=(S&-S).bit_length()-1
        prev=S&(S-1)
        size[S]=size[prev]+len(G[u])-2*(bits[u]&prev).bit_count()
        if size[S]>k:
            continue
        for a in pair:
            pair[a]&=S if S&(1<<a) else high&~S
        if not any(pair.values()):
            return False
    return any(pair.values())


def compare(G,k,seq,frames,expect,stats):
    M=D.matching_cover(G,k,frames)
    f=D.run_plan(G,k,M,seq,stats)
    require((f is not None)==expect, "status mismatch")
    if not expect:
        return
    require(set(f)==set(range(len(G))) and all(0<=a<k for a in f.values()),"domain")
    for u in range(len(G)):
        for v in G[u]:
            if u>=v:continue
            if (u,v) not in frames:
                require(f[u]!=f[v],"ordinary conflict")
            else:
                require((f[u],f[v]) not in frames[u,v],"matching conflict")


def full(G,k):
    out={}
    for uv in D.edges(G):
        p=list(range(k))
        r.shuffle(p)
        out[uv]=list(enumerate(p))
    return out


def cases(G,k):
    for _ in range(2):
        frames=full(G,k)
        if len(G)==k+1: # force an unbalanced triangle and a separate positive test
            frames[0,1]=list(enumerate([1,0]+list(range(2,k))))
            frames[1,2]=frames[0,2]=list(enumerate(range(k)))
        yield frames
    partial=full(G,k)
    for key,row in partial.items():
        if r.random()<.5: row.pop()
    partial[next(iter(partial))].clear()
    yield partial
    lists=[r.sample(range(k+2),k) for _ in G]
    if len(G)==k+1:
        lists[0]=list(range(k))
        lists[1]=list(range(1,k+1))
    yield {(u,v):[(i,lists[v].index(c)) for i,c in enumerate(lists[u]) if c in lists[v]]
           for u,v in D.edges(G)}


def main():
    stats=Counter()
    coloring=Counter()
    examples={}
    total=0
    for n,reference in enumerate([1,2,6,15,79,561,8161],5):
        data=(root/f"uniform{n}.g6").read_text('ascii').splitlines()
        require(len(data)==reference and len(set(data))==reference,"input graph count")
        count=Counter()
        for rec in data:
            G=D.from_g6(rec)
            k=min(map(len,G))
            require(k>=4 and len(G)==n,"input format")
            count[k]+=1
            total+=1
            work=Counter()
            sequence=D.plan(G,k,verify='--quick' not in sys.argv,stats=work)
            if has_large_edge_pair(G,k):
                work['stronger_than_edge_case']+=1
            for key in ('mixed','vertex','later_piece','q=1','q=0','degree_drop','stronger_than_edge_case'):
                if work[key]:
                    examples.setdefault(key,(rec,k))
            stats.update(work)
            compare(G,k,sequence,{},n!=k+1,coloring)
            for f in cases(G,k):
                compare(G,k,sequence,f,True,coloring)
        print('order',n,'by k',sorted(count.items()),'total',len(data),flush=True)
    print('local connectivity rechecked by split flows:', '--quick' not in sys.argv)
    print('graphs',total,'assignments',5*total,'ordinary complete exceptions',7)
    print('plan',dict(sorted(stats.items())))
    print('cover runs',dict(sorted(coloring.items())))
    print('example graph6',dict(sorted(examples.items())))
    print('All checks passed.')


if __name__=='__main__':
    main()

