"""Generate anchor-only CNFs for n = 4,...,10 including one additional edge at n=10."""
import study

for n in range(4, 11):
    study.prove(n, anchored=True)
