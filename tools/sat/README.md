# Small orders in Section 2

Run `python3 tools/sat/regenerate.py --check` from the paper root with the pinned Lean toolchain. Omit `--check` to rewrite SatProof.lean. The generator uses temporary storage, Python's standard library and the CaDiCaL included with Lean. The build itself uses only the committed proof. A solver update may change the generated proof.

SatCaption and SatCombined cover every simple graph on Fin n of minimum degree at least three for 1 ≤ n ≤ 9 and 1 ≤ n ≤ 10 respectively. SatBridge labels one vertex 0 and three neighbours 1, 2, 3. At order 10, vertex 1 must have a neighbour outside those four unless 0,2,1,3,0 is a four-cycle. Give such a neighbour label 4. Requiring a neighbour outside each excluded pair expresses the minimum degree condition.

The generator repeatedly adds up to 400 concrete eight-cycle exclusions from each satisfying assignment. Once unsatisfiable, it requests an LRAT proof and retains the dependencies of the empty clause. SatBridge checks every retained input. SatRup verifies positive reverse unit propagation hints against earlier clauses. The final clause must be empty. SatProof checks batches of 128 steps and includes a rejection test for a self-reference at every order. Neither solver correctness nor completeness of the blocker list is needed for the graph theorems.

## Feasibility beyond ten

A separate experiment uses lexicographic row constraints. To reproduce the search in a temporary directory, from the repository root run

```sh
d=$(mktemp -d)
cp tools/sat/study.py tools/sat/pack.py "$d/"
python3 "$d/study.py" 10 16 --limit 90
python3 - "$d" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
import pack
for n in range(10, 17):
    print(n, pack.parse(Path(sys.argv[1]) / f'n{n}')[-1])
PY
```

The local experiment retained 71,759 propagation hints at order 13 and 1,413,158 at order 16. The latter took about 27 seconds of discovery and under a second of final SAT solving. These are measurements of a separate encoding. The graph proofs above do not use the lexicographic clauses. Going further requires a proof of symmetry reduction, a way to split the cases with proved coverage, and measurements of the combined certificate replay. Orders 11–23 remain outside the formalized lower bound.

The optional `--all-pairs` flag compares each pair of rows instead of adjacent rows alone. Run it in a fresh temporary directory using the same commands above. At order 16 this reduced retained hints to 1,286,625 while increasing discovery time to roughly 34 seconds. Both experiments still need a graph-level proof for the symmetry constraints.
