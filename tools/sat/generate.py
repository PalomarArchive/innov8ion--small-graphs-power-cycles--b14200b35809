"""Generate anchor-only CNFs for n = 4,...,10 including one additional edge at n=10."""
import study
natural=study.makebase
def rooted(n,sym):
    edge,_,cs=natural(n,False)
    cs.extend([[edge[0,v]] for v in [1,2,3]])
    if n==10:cs.append([edge[1,4]])
    return edge,len(edge),cs
study.makebase=rooted
for n in range(4,11):study.prove(n)
