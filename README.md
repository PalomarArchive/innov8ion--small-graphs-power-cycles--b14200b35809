# A Correction to Exoo’s 450-Vertex Construction for the Erdős–Gyárfás Conjecture

This Lean 4 project formalizes Proposition 4.1 and Theorem 4.2 of
[Daniel Garcia’s paper](https://arxiv.org/abs/2609.04686v1).
It compares two ways to connect the same thirty copies of a 15-vertex graph.

* **Original construction.** In the Tutte–Coxeter graph the cycle
  `0–17–18–5–6–23–22–1–0` alternates between chords and outer edges.
  The expansion with every distinguished terminal facing a chord has a 32-cycle.
* **Repair.** In Garcia’s Appendix A orientation the expansion is cubic, has
  450 vertices and has no simple cycle of length 4, 8, 16 or 32. It therefore
  witnesses the upper bound *f*(5) ≤ 450.

Here *f*(5) denotes the smallest order of a cubic graph avoiding those four
cycle lengths. These results neither establish optimality nor resolve the
Erdős–Gyárfás conjecture. The paper’s separate 24-vertex lower bound and
its general bounds are outside the scope of this project.

## Reading the proof

[Challenge.lean](Challenge.lean) defines both graphs and states the two results.
The proof targets in [Solution.lean](Solution.lean) use the same definitions.
The vertex pair `(x,i)` means vertex `i` of the copy at base vertex `x`.
A simple cycle is a Mathlib `SimpleGraph.Walk.IsCycle`.

The original cycle can be checked by following its vertices. For the repair,
consider a cycle that uses a link between copies. Delete that link. The rest
of the cycle connects its endpoints. Give each vertex a number so that
adjacent numbers differ by at most one on every remaining edge, and the two
endpoints differ by at least 33. The remaining path needs at least 33 steps.
Restoring the link gives a cycle of length at least 34.

[The generator](tools/labels.py) proposes one such labelling per link using
breadth-first search. Lean checks the endpoint gap and edge inequalities for
all 45 links. The argument does not require trusting the search or assuming
that the labels are exact distances. Cycles contained in a single copy are
handled separately.

## Reproducing the checks

Use the pinned Lean and Mathlib versions, Python 3.9 or later and Git.
From the repository root run

```bash
lake exe cache get
python3 tools/labels.py --check
lake build
./scripts/check-statements.sh
./scripts/check-lemma.sh Solution SmallGraphsPowerCycles.original SmallGraphsPowerCycles.repaired
```

To regenerate the distance labels, run `python3 tools/labels.py`. For local
kernel replay use `./scripts/kernels-local.sh`. On Linux with bubblewrap
available, use `./scripts/run-comparator.sh --skip-cache` for sandboxed comparison.

## Sources and credits

Daniel Garcia gives the correction to [Geoffrey Exoo’s construction](https://arxiv.org/abs/1403.5636).
This project follows Garcia’s labelling and the assignment in Appendix A.
The [results inventory](formalization.yaml) describes the scope and records related
work, including [a different 370-vertex construction](https://github.com/hipotures/heg).
The purpose here is to verify the specific correction.

David I. Goldstick maintains this formalization. AI assistance covered proof design,
implementation and statement review. See [CITATION.cff](CITATION.cff) for citation
information and [LICENSE](LICENSE) for the Apache 2.0 license.
