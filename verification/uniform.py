"""Polynomial coloring of uniformly k-connected simple graphs, k >= 4.

Python >= 3.10. No third-party dependencies. Vertices are 0..n-1.
solve(G, k) returns a k-coloring, or None for the complete obstruction.
solve(G, k, cover) solves a given correspondence assignment with k
local slots 0..k-1 at each vertex. A slot has only local meaning.
Use verify=True (the default) to check the uniform-connectivity promise.
"""
from collections import deque, Counter
from itertools import combinations, permutations
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for i,j in edges:
        require(0 <= i < n and 0 <= j < n and i != j, "non-simple edge")
        adj[i].add(j)
        adj[j].add(i)
    return tuple(frozenset(row) for row in adj)


def edges(G):
    return ((i,j) for i in range(len(G)) for j in sorted(G[i]) if i < j)


def from_g6(line):
    """Ordinary short graph6 records, n <= 62."""
    if isinstance(line,bytes):
        line=line.decode('ascii')
    line=line.strip()
    n=ord(line[0])-63
    require(0 <= n < 63 and len(line)==1+(n*(n-1)//2+5)//6, "short graph6 expected")
    pairs=((i,j) for j in range(n) for i in range(j))
    return graph(n,(uv for p,uv in enumerate(pairs)
                    if (ord(line[1+p//6])-63) & (32>>(p%6))))


def matching_cover(G,k,frames=None):
    """frames[(u,v)] for u<v is an iterable of pairs of conflicting slots.
    Unspecified edges default to equality. An empty iterable forbids nothing.
    """
    if frames is None:
        frames={}
    out={}
    for u,v in edges(G):
        f,g={},{}
        for i,j in frames.get((u,v),((i,i) for i in range(k))):
            require(0<=i<k and 0<=j<k and i not in f and j not in g,"not a matching")
            f[i]=j
            g[j]=i
        out[u,v]=f
        out[v,u]=g
    return out


def mixed_cut(G,x,y,weighted=True):
    """Lexicographic minimum of (order, |A|, |S|) for x in A and y in B.
    Edmonds-Karp in a split network. No flow package is required.
    """
    n=len(G)
    N=2*n
    source=2*x+1
    sink=2*y
    base=(n+1)**2 if weighted else 1
    inf=base*(n*n+n+2)
    residual=[{} for _ in range(N)]

    def add(i,j,capacity):
        residual[i][j]=residual[i].get(j,0)+capacity
        residual[j].setdefault(i,0)

    for i in range(n):
        add(2*i,2*i+1,base+int(weighted))
        add(2*i+1,2*i,inf)
        if weighted:
            add(2*i+1,sink,n+1)
        for j in G[i]:
            add(2*i+1,2*j,base)
    value=0
    while True:
        parent=[-1]*N
        parent[source]=source
        queue=deque([source])
        while queue and parent[sink]<0:
            a=queue.popleft()
            for b,c in residual[a].items():
                if c and parent[b]<0:
                    parent[b]=a
                    queue.append(b)
        if parent[sink]<0:
            break
        step=inf
        b=sink
        while b!=source:
            a=parent[b]
            step=min(step,residual[a][b])
            b=a
        b=sink
        while b!=source:
            a=parent[b]
            residual[a][b]-=step
            residual[b][a]+=step
            b=a
        value+=step
    A=frozenset(i for i in range(n) if parent[2*i+1]>=0)
    B=frozenset(i for i in range(n) if parent[2*i]<0)
    S=frozenset(range(n))-A-B
    order=len(S)+sum(len(G[u]&B) for u in A)
    check=order*base+((n+1)*len(A)+len(S) if weighted else 0)
    require(x in A and y in B and value==check, "split-network inconsistency")
    return order,A,S,B


def uniform(G,k):
    if len(G)<=k or min(map(len,G))!=k:
        return False
    return all(mixed_cut(G,u,v,False)[0]==k for u,v in combinations(range(len(G)),2))


def bfs(G,W,root):
    queue=[root]
    seen={root}
    for v in queue:
        for w in sorted((G[v]&W)-seen):
            queue.append(w)
            seen.add(w)
    return queue


def available(G,M,L,u,assigned):
    return L[u]-{M[v,u].get(assigned[v]) for v in G[u] if v in assigned}


def greedy(G,M,W,L,root,assigned):
    """All vertices but the root keep an uncolored neighbor.
    The caller guarantees slack at the root.
    """
    ans=dict(assigned)
    order=bfs(G,W,root)
    require(len(order)==len(W),"connected remainder required")
    for v in reversed(order):
        opts=available(G,M,L,v,ans)
        require(opts,"lost greedy slack")
        ans[v]=min(opts)
    return ans


def block_color(G,M,W,L,stats):
    """Degree-list assignment on one block, possibly a single edge."""
    for u in sorted(W):
        if len(L[u])>len(G[u]&W):
            stats['slack']+=1
            return greedy(G,M,W,L,u,{})
    if len(W)==1:
        return None
    for u in sorted(W):
        for v in G[u]&W:
            for a in sorted(L[u]):
                if M[u,v].get(a) not in L[v]:
                    stats['incomplete']+=1
                    return greedy(G,M,W-{u},L,v,{u:a})
    # Every edge now matches the two endpoint lists bijectively.
    r=len(L[min(W)])
    if r==2:
        start=min(W)
        for a in sorted(L[start]):
            ans={start:a}
            for v in bfs(G,W,start)[1:]:
                opts=available(G,M,L,v,ans)
                if not opts:
                    break
                ans[v]=min(opts)
            if len(ans)==len(W):
                stats['cycle']+=1
                return ans
        return None
    if r==len(W)-1:
        z=min(W)
        for u,v in combinations(sorted(W-{z}),2):
            for b in sorted(L[z]):
                a,c=M[z,u][b],M[z,v][b]
                if M[u,v].get(a)!=c:
                    stats['twisted_clique']+=1
                    return greedy(G,M,W-{u,v},L,z,{u:a,v:c})
        return None
    for z in sorted(W):
        for u,v in combinations(sorted(G[z]&W),2):
            if v in G[u] or len(bfs(G,W-{u,v},z))!=len(W)-2:
                continue
            b=min(L[z])
            stats['Brooks']+=1
            return greedy(G,M,W-{u,v},L,z,{u:M[z,u][b],v:M[z,v][b]})
    raise ValueError("no Brooks triple in a regular noncomplete block")


def leaf(G,W):
    """Find a smallest component after removal of a cut vertex."""
    best=None
    for v in sorted(W):
        unseen=set(W-{v})
        while unseen:
            U=frozenset(bfs(G,unseen,min(unseen)))
            unseen.difference_update(U)
            if len(U)<len(W)-1 and (not best or len(U)<len(best[0])):
                best=U,v
    return best


def degree_color(G,M,W,L,stats):
    """Return a coloring, or None precisely for a degree obstruction.
    For a leaf block store a witnessing extension for each retained slot.
    """
    W=frozenset(W)
    require(W and len(bfs(G,W,min(W)))==len(W),"empty/disconnected degree instance")
    L={v:set(L[v]) for v in W}
    require(all(len(L[v])>=len(G[v]&W) for v in W),"lists below degree")
    stack=[]
    while True:
        z=next((v for v in W if len(L[v])>len(G[v]&W)),None)
        if z is not None:
            stats['slack']+=1
            ans=greedy(G,M,W,L,z,{})
            break
        item=leaf(G,W)
        if not item:
            ans=block_color(G,M,W,L,stats)
            if ans is None:
                return None
            break
        U,v=item
        B=U|{v}
        r=len(G[v]&U)
        remaining=set(L[v])
        saved={}
        stats['leaf']+=1
        while len(remaining)>=r:
            A=set(sorted(remaining)[:r])
            trial=block_color(G,M,B,{**L,v:A},stats)
            if trial is None:
                # Exactly the r slots of A cannot extend to this block.
                # Outside A the matching to the block is unused at every neighbor.
                for a in remaining-A:
                    saved[a]=greedy(G,M,U,L,min(G[v]&U),{v:a})
                break
            saved[trial[v]]=trial
            remaining.remove(trial[v])
        L[v]=set(saved)
        W=W-U
        require(len(L[v])>=len(G[v]&W),"leaf count")
        stack.append((v,saved))
    for v,saved in reversed(stack):
        ans.update(saved[ans[v]])
    return ans

def plan(G,k,verify=True,stats=None):
    """Produce a color-independent recursion plan, outermost first."""
    require(k>=4 and len(G)>k, "k>=4, n>=k+1 required")
    if verify:
        require(uniform(G,k), "the graph is not uniformly k-connected")
    if stats is None:
        stats=Counter()
    V=frozenset(range(len(G)))
    H=frozenset(v for v in V if len(G[v])>k)
    optimal={}
    W=V
    out=[]
    while W:
        z=next((v for v in sorted(W) if len(G[v]&W)<k),None)
        if z is not None:
            out.append(('delete',z,frozenset()))
            stats['delete']+=1
            W=W-{z}
            continue
        X=H&W
        if len(X)<2:
            require(W==V, "a proper core needs at least two original high vertices")
            if not X:
                stats['regular']+=1
                out.append(('regular',None,W))
            else:
                x=min(X)
                stats['one']+=1
                out.append(('one',x,W-{x}))
            break
        best=None
        for u,v in permutations(sorted(X),2):
            if (u,v) not in optimal:
                optimal[u,v]=mixed_cut(G,u,v)
                stats['mincut']+=1
            order,A,S,B=optimal[u,v]
            require(order==k, "mixed cut order")
            key=(len(A),len(S))
            if not best or key<best[0]:
                best=key,A,S,B
        _,A,S,B=best
        require(len(X&A)==1 and not S&X,"terminal lemma")
        require(all(len(G[v]&A)>=2 for v in S),"single attachment in S")
        x=min(X&A)
        R=(W&(A|S))-{x}
        rest=W&B
        require(rest and R and len(bfs(G,R,min(R)))==len(R), "connected piece")
        require(all(len(G[v])==k and G[v]<=W for v in R),"degree conservation")
        q=len(G[x]&rest)
        ports={v for v in R if G[v]&rest}
        require(q<=1 and k-1<=len(ports)<=k-q, "contact bound")
        out.append(('piece',x,R))
        stats['piece']+=1
        stats['q='+str(q)]+=1
        stats['mixed' if S and len(S)<k else ('vertex' if S else 'edge')]+=1
        if len(G[x]&W)==k:
            stats['degree_drop']+=1
        if W!=V:
            stats['later_piece']+=1
        W=rest
    return out


def extend(G,M,k,R,x,assigned,stats):
    """Extend a coloring of the active part on the far side."""
    allslots=set(range(k))
    local={u:allslots-{M[v,u].get(assigned[v]) for v in G[u] if v in assigned}
           for u in R|{x}}
    for i in sorted(local[x]):
        L={u:(local[u]-{M[x,u].get(i)} if x in G[u] else local[u]) for u in R}
        trial=degree_color(G,M,R,L,stats)
        if trial is not None:
            stats['extended']+=1
            return {**trial,x:i}
        stats['retry']+=1
    raise ArithmeticError("all choices failed in the extension lemma")


def run_plan(G,k,M,sequence,stats=None):
    if stats is None:
        stats=Counter()
    ans={}
    for action,x,R in reversed(sequence):
        if action=='delete':
            free=set(range(k))-{M[y,x].get(ans[y]) for y in G[x] if y in ans}
            ans[x]=min(free)
        elif action=='regular':
            sol=degree_color(G,M,R,{u:set(range(k)) for u in R},stats)
            if sol is None:
                require(len(G)==k+1, "unexpected regular obstruction")
                return None
            ans.update(sol)
        else:
            ans.update(extend(G,M,k,R,x,ans,stats))
    require(len(ans)==len(G) and all(0<=ans[u]<k for u in ans),"invalid slots")
    require(all(M[u,v].get(ans[u])!=ans[v] for u,v in edges(G)),"conflict")
    return ans


def solve(G,k,cover=None,verify=True,stats=None):
    """If cover is given, use the output of matching_cover as this argument."""
    M=matching_cover(G,k) if cover is None else cover
    return run_plan(G,k,M,plan(G,k,verify,stats),stats)


def list_color(G,lists,k,verify=True):
    """Ordinary named-color lists, each with at least k distinct entries."""
    named=[list(dict.fromkeys(L))[:k] for L in lists]
    require(len(named)==len(G) and all(len(L)==k for L in named), "short lists")
    frames={(u,v):[(i,j) for i,x in enumerate(named[u])
                    for j,y in enumerate(named[v]) if x==y] for u,v in edges(G)}
    sol=solve(G,k,matching_cover(G,k,frames),verify=verify)
    return None if sol is None else {v:named[v][i] for v,i in sol.items()}


if __name__=="__main__":
    # Pass a graph6 record directly, or read one record per line.
    records=sys.argv[1:] if len(sys.argv)>1 else sys.stdin
    for line in records:
        G=from_g6(line)
        k=min(map(len,G))
        a=solve(G,k)
        print(line.strip(),k,"K_(k+1)" if a is None else ' '.join(str(a[i]) for i in range(len(G))))

