"""Exact computational cross-check for Garcia 2609.04686v1 Proposition 6.1.

All graphs are finite, simple, undirected and nonempty. No external packages.
"""
from itertools import combinations
from collections import Counter
from time import perf_counter

def breadth_first(n):
    """All cubic C4-free graphs with BFS numbering, possibly repeated up to isomorphism.

    Process vertices in discovery order. Previously undiscovered neighbours
    always get the next consecutive labels in some order. If the queue
    becomes empty before all vertices are known, start another component.
    Every isomorphism class admits such a labelling.
    """
    adj=[set() for _ in range(n)]
    def extend(i, seen):
        if i==n:
            yield tuple(tuple(sorted(row)) for row in adj)
            return
        seen=max(seen,i+1)
        need=3-len(adj[i])
        candidates=[j for j in range(i+1,seen) if len(adj[j])<3]
        for back in range(max(0,need-(n-seen)),min(need,len(candidates))+1):
            end=seen+need-back
            for sel in combinations(candidates,back):
                new=sel+tuple(range(seen,end))
                if any(adj[a] & adj[b] for a,b in combinations(tuple(adj[i])+new,2)
                       if a in new or b in new):continue
                # The only new 4-cycle would contain i and two of its
                # neighbours which already share some vertex other than i.
                for a in new:adj[i].add(a);adj[a].add(i)
                yield from extend(i+1,end)
                for a in new:adj[i].remove(a);adj[a].remove(i)
    yield from extend(0,0)

def iso(g,h):
    """Return a permutation from g to h, or None."""
    n=len(g)
    images=[]
    free=set(range(n))
    def extend(v):
        if v==n:return tuple(images)
        for w in sorted(free):
            if all((images[u] in h[w])==(u in g[v]) for u in range(v)):
                images.append(w);free.remove(w)
                p=extend(v+1)
                if p is not None:return p
                images.pop();free.add(w)
        return None
    return extend(0)

def cycles(g):
    """Simple base cycles once each, least vertex first, first step < last."""
    def visit(path):
        for v in g[path[-1]]:
            if v==path[0] and len(path)>=3 and path[1]<path[-1]:
                yield path
            elif v>path[0] and v not in path:
                yield from visit(path+(v,))
    for x in range(len(g)): yield from visit((x,))

def census(n):
    buckets={}
    for g in breadth_first(n):
        assert all(len(row)==3 and i not in row and all(i in g[j] for j in row)
                   for i,row in enumerate(g))
        key=tuple(sorted(Counter(map(len,cycles(g))).items()))
        assert 4 not in dict(key)
        reps=buckets.setdefault(key,[])
        if all(iso(g,h) is None for h in reps): reps.append(g)
    return sorted(g for reps in buckets.values() for g in reps)

def hits_required(length,triangles,sevens):
    """Least needed number of H7s whose marked edge is off this cycle."""
    low=length+triangles+2*sevens
    high=length+2*triangles+6*sevens
    for k in (16,8,4):
        if k<=high:return max(0,k-low+1)
    return 0

def options(length):
    """Optimistic feasibility, independently completing each cycle."""
    allowed=set()
    for n in range(length+1):
        for t in range(n+1):
            for h in range(n-t+1):
                m=length-n
                if any(hits_required(length,t+a,h+b)<=h+b
                       for a in range(m+1) for b in range(m+1-a)):
                    allowed.add((n,t,h))
    return allowed

allowed={i:options(i) for i in range(3,13)}

def size_profiles(g,cs):
    # At each step check every affected cycle against all possible
    # completions, allowing independent orientations per cycle.
    n=len(g)
    ordered=sorted(cs,key=len)
    affected=[[(c,allowed[len(c)]) for c in ordered if v in c] for v in range(n)]
    state=[0]*n
    def step(i):
        if i==n:
            yield tuple(state);return
        for state[i] in (1,3,7):
            for c,can in affected[i]:
                row=[state[v] for v in c if v<=i]
                if (len(row),row.count(3),row.count(7)) not in can:break
            else:yield from step(i+1)
    yield from step(0)

def orient(g,cs,sizes):
    """Generate all satisfying choices for the seven-vertex gadgets.
    -1 means H7 prime. Other values are the neighbour facing u in H7.
    -2 for vertices without any orientation choice.
    """
    constraints=[]
    for c in cs:
        t=sum(sizes[v]==3 for v in c)
        terms={}
        for j,v in enumerate(c):
            if sizes[v]==7:
                terms[v],=set(g[v])-{c[j-1],c[(j+1)%len(c)]}
        r=hits_required(len(c),t,len(terms))
        if r>0:constraints.append((r,terms))
    def solve(free,rest):
        # d is the set of available choices for each remaining vertex.
        d={v:set(g[v])|{-1} for v in free}
        for r,terms in rest:
            if r>len(terms):return
            if r==len(terms):
                for v,w in terms.items():
                    d[v]&={w}
                    if not d[v]:return
        if not free:
            yield tuple(result);return
        v=min(free,key=lambda x:(len(d[x]),-sum(x in ts for _,ts in rest),x))
        for w in sorted(d[v]):
            rem=[]
            for r,terms in rest:
                if v not in terms:rem.append((r,terms))
                else:
                    r-=w==terms[v]
                    if r:rem.append((r,{a:b for a,b in terms.items() if a!=v}))
            result[v]=w
            yield from solve(free-{v},rem)
    result=[-2]*len(g)
    yield from solve({v for v,s in enumerate(sizes) if s==7},constraints)

def check(g,cs,sizes,result):
    # Check interval arithmetic independently via exact finite sumsets.
    for c in cs:
        possible={len(c)}
        for j,v in enumerate(c):
            if sizes[v]==1:paths=[0]
            elif sizes[v]==3:paths=[1,2]
            else:
                p=result[v]
                assert p in g[v] or p==-1
                paths=range(2 if p in (-1,c[j-1],c[(j+1)%len(c)]) else 3,7)
            possible={a+b for a in possible for b in paths}
        assert not possible.intersection({4,8,16})

def exoo():
    """Petersen with outer vertex 0 split into a triangle 0,10,11."""
    adj=[set() for _ in range(12)]
    def edge(i,j):
        adj[i].add(j);adj[j].add(i)
    for i in range(5):
        edge(i+5,(i+2)%5+5)
    for i in range(1,5): edge(i,i+5)
    for i in range(4): edge(i,i+1)
    for i,j in ((10,4),(11,5),(0,10),(0,11),(10,11)):edge(i,j)
    return tuple(tuple(sorted(s)) for s in adj)

def impossible(items):
    needed=sum(r for r,_,_ in items)
    edges={}
    for r,terms,i in items:
        for x,y in terms.items():
            edges.setdefault(x,Counter())[y]+=1
    return sum(max(counts.values()) for counts in edges.values()) < needed

def obstruction(g,cs,sizes):
    constraints=[]
    for idx,c in enumerate(cs):
        t=sum(sizes[v]==3 for v in c)
        terms={}
        for j,v in enumerate(c):
            if sizes[v]==7:
                terms[v],=set(g[v])-{c[j-1],c[(j+1)%len(c)]}
        r=hits_required(len(c),t,len(terms))
        if r>0:constraints.append((r,terms,idx))
    # Try a small subfamily before using the complete list.
    for l in (2,3,4):
        for a in combinations(constraints,l):
            if impossible(a):return [x[2] for x in a]
    if impossible(constraints):return [x[2] for x in constraints]
    raise ValueError(('no counting obstruction',g,sizes))

def refutation(g,cs,bound):
    """Certificate tree over vertex sizes. Leaves carry base cycles."""
    n=len(g)
    members=[[j for j,c in enumerate(cs) if v in c] for v in range(n)]
    prefix=[0]*n
    def step(i,order):
        if order>bound:return 0
        if i:
            for j in members[i-1]:
                c=cs[j]
                row=[prefix[v] for v in c]
                if hits_required(len(c),row.count(3),row.count(7))>row.count(7)+3*row.count(0):
                    return j+1
        if i==n:return {"cuts":obstruction(g,cs,prefix)}
        children=[]
        for prefix[i] in (1,3,7):
            children.append(step(i+1,order+prefix[i]-1))
        prefix[i]=0
        return children
    return step(0,n)

def generate():
    rows=[]
    for n in (10,12):
        reps=census(n)
        index={}
        row0=len(rows)
        for i,g in enumerate(reps):
            cs=sorted(cycles(g),key=lambda c:(len(c),c))
            sig=tuple(sorted(map(len,cs)))
            index.setdefault(sig,[]).append(i)
            ex=iso(g,exoo()) if n==12 else None
            sizes=list(size_profiles(g,cs))
            solutions=[]
            for s in sizes:
                for mark in orient(g,cs,s):
                    check(g,cs,s,mark)
                    solutions.append((s,mark))
            tree=refutation(g,cs,77 if ex else 78)
            rows.append(dict(graph=g,cycles=cs,tree=tree,exoo=ex,
                             profiles=len(sizes),solutions=solutions,images=[]))
        for a in breadth_first(n):
            sig=tuple(sorted(map(len,cycles(a))))
            for i in index[sig]:
                p=iso(a,reps[i])
                if p is not None:
                    rows[row0+i]['images'].append(p)
                    break
            else:raise ValueError('BFS graph not covered')
    return rows

def summary(rows):
    totals=Counter()
    def visit(t):
        if isinstance(t,list):
            totals['splits']+=1
            for c in t:visit(c)
        elif isinstance(t,int):totals['single' if t else 'overweight']+=1
        else:totals['cuts_'+str(len(t['cuts']))]+=1
    for no,r in enumerate(rows,1):
        totals['profiles']+=r['profiles']
        totals['BFS graphs']+=len(r['images'])
        visit(r['tree'])
        orders=dict(sorted(Counter(sum(s) for s,m in r['solutions']).items()))
        print('Base %2d, n=%2d, BFS images=%3d, profiles=%3d, solutions by order=%s%s'%
              (no,len(r['graph']),len(r['images']),r['profiles'],orders,
               ' (Exoo)' if r['exoo'] else ''))
    print(dict(sorted(totals.items())))

if __name__=='__main__':
    import sys,json
    if not __debug__: raise SystemExit('run without -O')
    if len(sys.argv)!=2:raise SystemExit('usage: python3 census.py OUTPUT.json')
    t=perf_counter()
    data=generate()
    summary(data)
    with open(sys.argv[1],'w',encoding='ascii') as out:
        json.dump(data,out,sort_keys=True,separators=(',',':'))
        out.write('\n')
    print('seconds %.3f'%(perf_counter()-t))
