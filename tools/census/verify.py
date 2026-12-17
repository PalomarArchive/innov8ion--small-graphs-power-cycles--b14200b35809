"""Independent checker for the lower bound, uniqueness and one witness in Prop 6.1."""
from itertools import combinations
from collections import Counter
import json,sys

def labelled(n):
    # In discovery order, each newly discovered group is a consecutive suffix.
    def rec(g,i):
        if i==n:
            yield tuple(sorted(g));return
        end=max([i]+[y for x,y in g])
        need=3-sum(y==i for x,y in g)
        for new in combinations(range(i+1,n),need):
            tail=[v for v in new if v>end]
            if tail!=list(range(end+1,end+1+len(tail))):continue
            h=g+[(i,v) for v in new]
            adj=[set() for _ in range(n)]
            for a,b in h:adj[a].add(b);adj[b].add(a)
            if max(map(len,adj))>3:continue
            if any(len(a&b)>1 for a,b in combinations(adj,2)):continue
            yield from rec(h,i+1)
    yield from rec([],0)

def validate_cycle(g,c):
    assert 3<=len(c)==len(set(c))
    assert all(0<=v<len(g) and c[i-1] in g[v] for i,v in enumerate(c))

def check_tree(g,cs,tree,bound):
    """A selected length k no greater than the guaranteed maximum forces
    each valid assignment's lower endpoint to be at least k+1. Bound the
    sum of these lower endpoints over all listed cycles using, at each
    7-vertex gadget, the most frequent off-cycle edge. On unassigned vertices
    allow all three steps, even if they cannot be simultaneous."""
    def step(tree,prefix):
        if isinstance(tree,list):
            assert len(tree)==3 and len(prefix)<len(g)
            for child,size in zip(tree,(1,3,7)):step(child,prefix+[size])
            return
        if tree==0:
            assert sum(prefix)+len(g)-len(prefix)>bound
            return
        ids=[tree-1] if isinstance(tree,int) else tree['cuts']
        need=cap=0
        count=[Counter() for _ in g]
        for idx in ids:
            assert 0<=idx<len(cs)
            c=cs[idx]
            top=len(c)
            cap+=len(c)
            for i,v in enumerate(c):
                if v>=len(prefix):cap+=3;continue
                size=prefix[v]
                top+=size-1
                if size==3:cap+=1
                if size==7:
                    cap+=2
                    off,=set(g[v])-{c[i-1],c[(i+1)%len(c)]}
                    count[v][off]+=1
            need+=max(k+1 for k in (4,8,16) if k<=top)
        cap+=sum(max(row.values(),default=0) for row in count)
        assert cap<need
    step(tree,[])

def witness(g,s,m):
    # Directly check one expanded graph without any window assumptions.
    assert sum(s)==78 and s.count(7)==11 and s.count(1)==1
    adj=[set() for _ in range(78)]
    def edge(x,y):
        assert x!=y and x not in adj[y]
        adj[x].add(y);adj[y].add(x)
    ports=[]
    a=0
    for v,k in enumerate(s):
        if k==1:ports.append({x:a for x in g[v]})
        else:
            assert m[v] in g[v]
            ports.append(dict(zip([m[v]]+sorted(set(g[v])-{m[v]}),range(a,a+3))))
            for x,y in ((1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)):
                edge(a+x,a+y)
        a+=k
    for x,row in enumerate(g):
        for y in row:
            if x<y:edge(ports[x][y],ports[y][x])
    assert all(len(v)==3 for v in adj)
    def walk(root,v,seen):
        if len(seen) in (4,8,16):assert root not in adj[v]
        if len(seen)<16:
            for w in adj[v]-seen:
                if w>root:walk(root,w,seen|{w})
    for i in range(78):walk(i,i,{i})

def check(rows):
    if not __debug__:raise RuntimeError("run without -O")
    found=set()
    witnesses=0
    for row in rows:
        g=row['graph'];n=len(g)
        for i,a in enumerate(g):
            assert i not in a and len(a)==len(set(a))==3
            assert all(0<=v<n and i in g[v] for v in a)
        for p in row['images']:
            assert sorted(p)==list(range(n))
            found.add(tuple((i,j) for i,j in combinations(range(n),2) if p[j] in g[p[i]]))
        for c in row['cycles']:validate_cycle(g,c)
        p=row['exoo']
        if p:
            assert n==12 and sorted(p)==list(range(12))
            pet=[{1,10,11},{0,2,6},{1,3,7},{2,4,8},{3,10,9},{11,7,8},
                 {1,8,9},{2,5,9},{3,5,6},{4,6,7},{0,4,11},{0,5,10}]
            assert all({p[y] for y in g[x]}==pet[p[x]] for x in range(n))
            witness(g,*row['solutions'][0]);witnesses+=1
        check_tree(g,row['cycles'],row['tree'],77 if p else 78)
    assert witnesses>0
    expected=set()
    for n in (4,6,8,10,12):
        graphs=set(labelled(n))
        print('BFS',n,len(graphs))
        expected.update(graphs)
    assert found==expected

if __name__=='__main__':
    if not __debug__:raise SystemExit('run without -O')
    with open(sys.argv[1],encoding='ascii') as f:check(json.load(f))
    print('PASS: lower bound 78, equality only on the Petersen-plus-triangle base, direct witness.')
