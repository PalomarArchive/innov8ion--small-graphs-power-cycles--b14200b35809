# A Correction to Exoo’s 450-Vertex Construction for the Erdős–Gyárfás Conjecture

This Lean 4 project formalizes Proposition 4.1 and Theorem 4.2 of
[Daniel Garcia’s paper](https://arxiv.org/abs/2609.04686v1).
It compares two ways to connect the same thirty copies of a 15-vertex graph.

* **Original construction.** In the Tutte–Coxeter graph the cycle
  `0–17–18–5–6–23–22–1–0` alternates between chords and outer edges.
  The expansion with *u* facing the chord, *v* the successor and *w* the
  predecessor has a 32-cycle.
* **Repair.** Garcia’s Appendix A assigns a neighbour to *u* at each vertex.
  We assign *v* and *w* to the two remaining neighbours in successor,
  predecessor, chord order. This gives a cubic graph on 450 vertices with
  no simple cycle of length 4, 8, 16 or 32. It witnesses *f*(5) ≤ 450.

Here *f*(5) denotes the smallest order of a cubic graph avoiding those four
cycle lengths. These results neither establish optimality nor resolve the
Erdős–Gyárfás conjecture. The paper’s separate 24-vertex lower bound and
its general bounds are outside the scope of this project.

## Reading the proof

[Challenge.lean](Challenge.lean) defines both graphs and states the two results.
The proof targets in [Solution.lean](Solution.lean) use the same definitions.
The vertex pair `(x,i)` means vertex `i` of the copy at base vertex `x`.
A simple cycle is a Mathlib `SimpleGraph.Walk.IsCycle`.

[The original graph proof](SmallGraphsPowerCycles/Lemmas/Original.lean) gives
explicit vertex lists for both cycles and checks adjacency and simplicity.
For the repair, [the degree proof](SmallGraphsPowerCycles/Lemmas/Regular.lean)
collects incident edges in both directions, proves that the resulting sets
are exactly the graph’s neighbourhoods and counts three neighbours at each
of the 450 vertices.

Now consider a cycle that uses a link between copies. Delete that link. The rest
of the cycle connects its endpoints. Give each vertex a number so that
adjacent numbers differ by at most one on every remaining edge, and the two
endpoints differ by at least 33. The remaining path needs at least 33 steps.
Restoring the link gives a cycle of length at least 34.

[The generator](tools/labels.py) proposes one such labelling per link using
breadth-first search. Lean checks the endpoint gap and edge inequalities for
all 45 links. The argument does not require trusting the search or assuming
that the labels are exact distances.

[A cycle that uses no link](SmallGraphsPowerCycles/Lemmas/Internal.lean)
projects to a simple cycle of the same length in one 15-vertex copy. That
rules out lengths 16 and 32. For lengths 4 and 8, Lean checks a search from
each of the 15 starting vertices. The proof shows that every simple cycle
of the requested length would be found by that search.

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

## Results in the paper

<!-- results-table:begin -->
| In the paper | Lean declaration | Status | Note |
|---|---|---|---|
| arXiv:2609.04686v1, Section 1, equation (1), elementary reformulation via f(k) | none | not formalized | The global equivalence is outside Section 4. |
| arXiv:2609.04686v1, Theorem 2.1 (also introduction and Table 1), orders through 23 | none | not formalized | No formal replay of the SAT ladder. |
| arXiv:2609.04686v1, Corollary 2.2, lower bound 24 and sharpness for avoiding 4 and 8 | none | not formalized | The 24-vertex extremal problem is outside scope. |
| arXiv:2609.04686v1, Section 2.1, Table 1 caption and Remark 2.3, C4-free order, soundness of lexicographic symmetry breaking and reductions | none | not formalized | No general minimum degree lower bounds or search reductions. |
| arXiv:2609.04686v1, Lemma 3.2, window lemma | none | not formalized | Only the specific Section 4 graphs are addressed. |
| arXiv:2609.04686v1, Section 3, internal cycle lengths of H15 | `SmallGraphsPowerCycles.gadget_safe` | partial | The private supporting lemma excludes lengths 4, 8, 16 and 32 in H15. It does not exhibit the remaining lengths and is outside the two compared theorems. |
| arXiv:2609.04686v1, Section 3, H7 internal cycles, H7 and H15 terminal paths and length intervals | none | not formalized | We omit the H7 spectrum, the terminal path sets and the interval formulas. |
| arXiv:2609.04686v1, Proposition 4.1 (also abstract and introduction) | `SmallGraphsPowerCycles.original` | proved | The Tutte–Coxeter cycle 0–17–18–5–6–23–22–1–0 alternates chords and outer edges. Exoo’s expansion with u facing the chord, v the successor and w the predecessor contains a 32-cycle. |
| arXiv:2609.04686v1, Theorem 4.2 (also abstract, introduction and Appendix A construction) | `SmallGraphsPowerCycles.repaired` | proved | With u facing the Appendix A choice and v then w assigned to the remaining neighbours in successor, predecessor, chord order, the expansion is cubic on 450 vertices without 4-, 8-, 16- or 32-cycles, witnessing f(5) ≤ 450. |
| arXiv:2609.04686v1, Remark 4.3, G78, G420, literal orientation and count of valid orientations | none | not formalized | Other reconstructions, the orientation count and the claim about all 144 Hamiltonian cycles in the proof of Proposition 4.1 are outside scope. |
| arXiv:2609.04686v1, Theorem 5.1 (also abstract and introduction), general bound and f(6) | none | not formalized | No asymptotic family or 32,640-vertex construction. |
| arXiv:2609.04686v1, Lemma 5.2, counting obstruction | none | not formalized | The 64-cycle obstruction is outside scope. |
| arXiv:2609.04686v1, Abstract and introduction, exclusion of bases of girth at most 13 | none | not formalized | No general girth obstruction is claimed. |
| arXiv:2609.04686v1, Section 5, exponent comparison, thresholds for 64, cage counts, AGL examples, edge counts and orientation tests | none | not formalized | These consequences and searches are outside scope. |
| arXiv:2609.04686v1, Proposition 6.1 (also abstract and introduction), optimal order 78 and uniqueness of base | none | not formalized | No optimality search. |
| arXiv:2609.04686v1, Proposition 6.2, vertex and edge gadget censuses | none | not formalized | No classification of gadgets. |
| arXiv:2609.04686v1, Section 6, H7 prime path sets and proposed two-terminal obstruction route | none | not formalized | Other gadgets and the conditional construction are outside scope. |
| arXiv:2609.04686v1, Proposition 7.1, short even cycles through order 19 | none | not formalized | No SAT replay. |
| arXiv:2609.04686v1, Section 7, lower bound 20 for the proposed base | none | not formalized | This consequence of Proposition 7.1 is outside scope. |
| arXiv:2609.04686v1, Remark 7.2, congruence obstruction | none | not formalized | No general divisibility theorem. |
| arXiv:2609.04686v1, Section 8, computational checks of graph data and DRAT certificates | none | not formalized | We do not verify the archive or its SAT pipeline. |
| arXiv:2609.04686v1, Appendix A, exchange of v and w, 12 chord choices and coverage of 90 cycles | none | not formalized | The assignment is used directly without asserting these auxiliary facts. |
<!-- results-table:end -->

## Sources and credits

Daniel Garcia gives the correction to [Geoffrey Exoo’s construction](https://arxiv.org/abs/1403.5636).
This project uses Exoo’s labelling as given by Garcia and the assignment in Appendix A.
The [results inventory](formalization.yaml) describes the scope and records related
work, including [a different 370-vertex construction](https://github.com/hipotures/heg).
The purpose here is to verify the specific correction.

David I. Goldstick maintains this formalization. AI assistance covered proof design,
implementation and statement review. See [CITATION.cff](CITATION.cff) for citation
information and [LICENSE](LICENSE) for the Apache 2.0 license.
