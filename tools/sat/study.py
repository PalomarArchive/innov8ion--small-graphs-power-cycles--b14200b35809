"""Regenerate a graph CNF with lazy 8-cycle exclusions and certify it with LRAT.
Uses Lean's bundled CaDiCaL. No nonstandard Python dependencies.
"""
from itertools import combinations
from pathlib import Path
import argparse, subprocess, time
D=Path(__file__).resolve().parent
solver=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip())/'bin'/'cadical'
def makebase(n, use_sym=True, all_pairs=False):
    vertices=range(n)
    edge={p:m for m,p in enumerate(combinations(vertices,2),1)}
    def e(a,b): return edge[min(a,b),max(a,b)]
    k=len(edge)
    cls=[]
    for i in vertices:
        others=[j for j in vertices if j!=i]
        for excluded in combinations(others,2):
            cls.append([e(i,j) for j in others if j not in excluded])
    for a,b,c,d in combinations(vertices,4):
        for x,y,z in [(b,c,d),(b,d,c),(c,b,d)]:
            cls.append([-e(a,x),-e(x,y),-e(y,z),-e(z,a)])
    if use_sym:
        pairs = combinations(vertices,2) if all_pairs else ((i,i+1) for i in range(n-1))
        for i,h in pairs:
            ds=[]
            for j in vertices:
                if j in (i,h):continue
                x,y=e(i,j),e(h,j)
                cls.append(ds+[x,-y])
                k+=1
                cls.extend([[-k,x],[-k,-y]])
                ds.append(k)
    return edge,k,cls
def forbidden8(n,edge,model):
    adj=[set() for _ in range(n)]
    for (i,j),x in edge.items():
        if x in model:
            adj[i].add(j);adj[j].add(i)
    assert min(map(len,adj))>=3
    assert all(len(adj[i]&adj[j])<2 for i,j in edge)
    def step(p):
        if len(p)==8:
            if p[0] in adj[p[-1]] and p[1]<p[-1]:
                yield [-edge[min(a,b),max(a,b)] for a,b in zip(p,p[1:]+p[:1])]
            return
        for q in sorted(adj[p[-1]]):
            if q>p[0] and q not in p:yield from step(p+[q])
    for a in range(n):yield from step([a])
def prove(n, sym=True, limit=60, *, all_pairs=False, anchored=False):
    root=D/('n%d%s'%(n,'' if sym else 'nosym'));root.mkdir(exist_ok=True)
    cnf=root/'g.cnf';proof=root/'g.lrat'
    edge,k,cs=makebase(n,sym and not anchored,all_pairs)
    if anchored:
        cs.extend([[edge[0,v]] for v in [1,2,3]])
        if n==10:cs.append([edge[1,4]])
    base=len(cs);nr=0
    start=time.perf_counter()
    def dump():cnf.write_text(f'p cnf {k} {len(cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cs))
    while True:
        dump()
        nr+=1
        p=subprocess.run([str(solver),'-q',str(cnf)],capture_output=True,text=True,timeout=limit)
        if p.returncode==20:break
        assert p.returncode==10,(p.stdout,p.stderr)
        model=set(int(q) for l in p.stdout.splitlines() if l.startswith('v ') for q in l.split()[1:])
        new=list(forbidden8(n,edge,model))[:400]
        if not new:raise ValueError(f'witness {n}: {model}')
        cs.extend(new)
        if time.perf_counter()-start>limit:print(n,'stopped',nr,len(cs));return
    ready=time.perf_counter()
    p=subprocess.run([str(solver),'-q','--lrat','--no-binary',str(cnf),str(proof)],capture_output=True,text=True,timeout=limit)
    assert p.returncode==20,(p.stdout,p.stderr)
    secs=time.perf_counter()-ready
    adds=deletes=hints=maxlen=0
    for l in proof.read_text().splitlines():
        a=l.split()
        if a[1]=='d':deletes+=1;continue
        adds+=1
        terms=a.index('0')-1
        maxlen=max(maxlen,terms)
        hints+=len(a)-terms-3
    result=[n,int(sym and not anchored),k,base,nr,len(cs)-base,len(cs),round(ready-start,4),round(secs,4),proof.stat().st_size,adds,hints,deletes,maxlen]
    print(*result,sep=',',flush=True)
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('first',type=int);p.add_argument('last',type=int)
    modes=p.add_mutually_exclusive_group()
    modes.add_argument('--no-sym',action='store_true')
    modes.add_argument('--all-pairs',action='store_true')
    p.add_argument('--limit',type=int,default=60)
    a=p.parse_args()
    print('n,sym,vars,base,solves,blocked,total,cegar_s,solver_s,lrat_bytes,adds,hints,delete_lines,max_literals',flush=True)
    for n in range(a.first,a.last+1):prove(n,not a.no_sym,a.limit,all_pairs=a.all_pairs)
