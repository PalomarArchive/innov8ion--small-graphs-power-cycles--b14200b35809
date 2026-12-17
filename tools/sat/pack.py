"""Check LRAT positive hints, trim to dependency core, emit packed Lean proof."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
def mask(l):
    x=0
    for a in l:x|=1<<(2*(abs(a)-1)+(a<0))
    return x
def parse(d):
    cnf=(d/'g.cnf').read_text().splitlines()
    nv=int(cnf[0].split()[2])
    clauses={j:mask(map(int,l.split()[:-1])) for j,l in enumerate(cnf[1:],1)}
    base=len(clauses)
    hints={}
    with (d/'g.lrat').open() as f:
        for l in f:
            a=l.split()
            if a[1]=='d':continue
            j=int(a[0]);i=a.index('0')
            assert j not in clauses
            c=clauses[j]=mask(map(int,a[1:i]))
            act=[]
            for h in map(int,a[i+1:-1]):
                assert 0<h<j
                pivot=clauses[h]&~c
                if not pivot:
                    act.append((h,None));break
                assert pivot & (pivot-1)==0,(j,h,pivot)
                p=pivot.bit_length()-1
                c|=1<<(p^1)
                act.append((h,p))
            else: raise RuntimeError('no conflict')
            hints[j]=act
            if not clauses[j]:break
    assert not clauses[j]
    keep={j}
    for k in sorted(hints,reverse=True):
        if k in keep:keep.update(h for h,p in hints[k])
    ids={k:i for i,k in enumerate(sorted(keep))}
    nbase=sum(k<=base for k in keep)
    db=[clauses[k] for k in sorted(keep)]
    proof=[]
    nh=0
    for k in sorted(keep)[nbase:]:
        act=hints[k];nh+=len(act)
        assert len(act)<=65536
        h=ids[act[-1][0]]
        for x,p in reversed(act[:-1]):
            assert p<4096 and ids[x]<2**32
            h=h<<44|ids[x]<<12|p
        proof.append(h<<16|(len(act)-1))
    (d/'core.txt').write_text(' '.join(str(k) for k in sorted(keep)[:nbase])+'\n')
    return nv,db,nbase,proof,nh

def table(name,A,w,count,offset,*,direct=False):
    def block(a):
        v=0
        for j in reversed(a):
            assert j.bit_length()<=w
            v=(v<<w)|j
        return str(v)
    parts=[block(A[i:i+count]) for i in range(0,len(A),count)]
    def tree(l,r):
        if l+1==r:return parts[l]
        m=(l+r)//2
        if direct:
            return f'(cond (Nat.ble _j {m-1}) {tree(l,m)} {tree(m,r)})'
        return '(if Nat.ble _j '+str(m-1)+' then '+tree(l,m)+' else '+tree(m,r)+')'
    return f'''def {name} (x : Nat) : Nat :=
  let i := Nat.sub x {offset}
  let _j := Nat.div i {count}
  let block := {tree(0,len(parts))}
  Nat.mod (Nat.shiftRight block (Nat.mul {w} (Nat.mod i {count}))) {1<<w}
'''
