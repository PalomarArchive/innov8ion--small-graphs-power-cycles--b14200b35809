"""Graph-level proof generator for n in 4,...,10, including validation of every input clause."""
from itertools import combinations
from pathlib import Path
import sys
import pack
D=Path(__file__).resolve().parent

def one(n):
    edges=[(x,y) for x,y in combinations(range(n),2)]
    def mask(l):
        z=0
        for a in l:
            x,y=edges[abs(a)-1]
            z|=1<<(2*(y*y+x)+(a<0))
        return z
    pack.mask=mask
    d=D/('n'+str(n))
    _,db,base,pf,nh=pack.parse(d)
    labels=[]
    for i in range(n):
        for x,y in combinations([j for j in range(n) if j!=i],2):
            labels.append((1<<20)+i+32*x+1024*y)
    for a,b,c,d1 in combinations(range(n),4):
        for x,y,z in [(b,c,d1),(b,d1,c),(c,b,d1)]:labels.append((2<<20)+a+32*x+1024*y+32768*z)
    labels.extend([1,2,3])
    if n==10:
        labels.append(3145728)
        for line in (d/'g.cnf').read_text().splitlines()[len(labels)+1:]:
            cycle=[set(edges[-int(k)-1]) for k in line.split()[:-1]]
            assert len(cycle)==8
            vertices=[next(iter(cycle[j-1]&edge)) for j,edge in enumerate(cycle)]
            labels.append((1<<32)+sum(x<<(4*i) for i,x in enumerate(vertices)))
    labels=[labels[int(k)-1] for k in (d/'core.txt').read_text().split()]
    root=f'Case{n}'
    print(f'namespace {root}')
    print(pack.table('db',db,2*n*n,32,0))
    print(pack.table('src',labels,33,256,0))
    w=max(v.bit_length() for v in pf)
    print(pack.table('pf',pf,w,max(1,12000//w),base))
    print(f'theorem damaged : step db (fun i => if i = {base} then {base<<16} else pf i) {base} = false := by decide +kernel')
    i=base
    batch=128
    while i<len(db):
        cnt=min(batch,len(db)-i)
        print(f'theorem valid{i} : batch db pf {i} {cnt} = true := by decide +kernel')
        i+=cnt
    print(f'theorem unsat : Refuted db {base} := by')
    print(f'  apply refuted (len := {len(db)-1}) _ (by decide +kernel)')
    print('  intro a ha h')
    for j in range(base,len(db),batch):print(f'  have h := batch_sound ha h valid{j}')
    print('  exact h')
    if n==10:
        print(f'theorem inputs : groundedTen {base} src db = true := by decide +kernel')
        print(f"""open scoped Classical in
theorem lower (G : SimpleGraph (Fin 10)) (hd : ∀ v, 3 ≤ G.degree v) :
    (∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 4) ∨
    (∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 8) :=
  forcedTen inputs unsat G hd
end {root}""")
        return
    print(f'theorem inputs : grounded {n} {base} src db = true := by decide +kernel')
    print(f'''open scoped Classical in
theorem lower (G : SimpleGraph (Fin {n})) (hd : ∀ v, 3 ≤ G.degree v) :
    ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 4 :=
  forced (by decide) inputs unsat G hd
end {root}''')
print('''module
public import SmallGraphsPowerCycles.Lemmas.SatBridge
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace VerifiedSat
open TinyRup''')
for n in map(int,sys.argv[1:]):one(n)
print('end VerifiedSat')
