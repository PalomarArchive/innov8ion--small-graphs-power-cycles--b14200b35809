# A Correction to Exoo’s 450-Vertex Construction for the Erdős–Gyárfás Conjecture

This Lean 4 project formalizes selected results from
[Daniel Garcia’s paper](https://arxiv.org/abs/2609.04686v1).
The correction in Section 4 compares two ways to connect the same thirty
copies of a 15-vertex graph.

* **Original construction.** In Exoo’s labelling of the Tutte–Coxeter graph as given by Garcia, the cycle
  `0–17–18–5–6–23–22–1–0` alternates between chords and outer edges.
  The expansion with *u* facing the chord, *v* the successor and *w* the
  predecessor has a 32-cycle.
* **Repair.** Garcia’s Appendix A assigns a neighbour to *u* at each vertex.
  We assign *v* and *w* to the two remaining neighbours in successor,
  predecessor, chord order. This gives a cubic graph on 450 vertices with
  no simple cycle of length 4, 8, 16 or 32. It witnesses *f*(5) ≤ 450.

For each *k*, *f*(*k*) denotes the smallest order of a nonempty cubic graph
with no simple cycle of length 2ᵐ for 0 ≤ *m* ≤ *k*. Lean proves the bounds
by exhibiting graphs. It does not define the minimum.

## Other results

* For nonempty simple graphs of minimum degree at least three, we prove
  that orders 1–9 force a 4-cycle and orders 1–16 force a 4- or 8-cycle.
  **Orders 17–23 are outside this formalization.** The 24-vertex example
  establishes the existence half of the paper’s sharpness claim.
* Cubic examples give *f*(3) ≤ 24, *f*(4) ≤ 78 and *f*(6) ≤ 30,720.
  The last uses a smaller base than the one cited in Garcia’s bound of
  32,640. We make no claim of priority or optimality.
* We prove the cycle-length form of the window lemma, the complete cycle
  and terminal path spectra of H₇ and H₁₅, the H₁₅ interval formula,
  the general construction in Theorem 5.1 and a counting obstruction
  for 64-cycles.

The [separate Python census](tools/census/README.md) checks the optimum
of 78 and the base attaining it within the library and base restrictions
of Proposition 6.1. That certificate is outside Lean. The full
Erdős–Gyárfás conjecture remains outside the scope of this project.

## Reading the proof

[Challenge.lean](Challenge.lean) states the twelve compared theorems.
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

### Why the window formula works

A cubic base has only three links at a copy. A simple cycle crossing its
boundary uses exactly two of them. In [the window proof](SmallGraphsPowerCycles/Lemmas/Window.lean)
we cut at one link, record the remaining base walk and add the lengths of
simple paths in the copies. Conversely, any such compatible paths lift a
base cycle to a simple cycle. The statement characterizes which lengths
occur. It permits a different internal graph at each vertex on a shared
label type.

[The spectra](SmallGraphsPowerCycles/Lemmas/Spectra.lean) give two possible
intervals of internal path lengths for H₁₅. A visit using *u* contributes
3 to 14 edges, and a visit between *v* and *w* contributes 5 to 14.
Including the links, a base cycle of length ℓ with *a* visits using *u*
therefore contributes every length from 6ℓ − 2*a* through 15ℓ. In
particular, all such lengths are at least 4ℓ.

[The bounds](SmallGraphsPowerCycles/Lemmas/Bounds.lean) use this interval
in two ways. For *k* ≥ 4, a nonempty finite cubic base of girth greater
than 2^(*k*−2) gives a cubic graph on 15 times as many vertices avoiding
powers of two through 2^*k*. For 13 ≤ ℓ ≤ 16, avoiding 64 requires
*a* ≤ 3ℓ − 33 on every ℓ-cycle. Summing this inequality over a finite
set of tours gives the counting obstruction. The formal statement allows
any lower bound at each vertex on how often each incident edge occurs.
[The sanity examples](SmallGraphsPowerCycles/Basic.lean) include three
14-cycles on a cubic graph covering each edge twice.

[The large base proof](SmallGraphsPowerCycles/Lemmas/LargeBase.lean) checks
cubicity and rules out cycles of length at most 16. Four adjacency-preserving
injections reduce the possible starting vertices to four roots. Around
each root the labels rise by one in both directions along the first eight
steps of any possible short cycle. At length 16 the two approaches to the
midpoint would give it two distinct neighbours with smaller labels, which
the certificate excludes.

### Smaller orders

[The finite witnesses](SmallGraphsPowerCycles/Lemmas/Witnesses.lean) use
neighbour tables and a search for simple cycles starting at their least
vertex. Lean checks the distance estimates that allow pruning.
[The SAT proofs](tools/sat/README.md) cover all nonempty orders through 16.
Through order 10 we fix labels for a vertex and some of its neighbours.
For orders 11–16, [the symmetry lemma](SmallGraphsPowerCycles/Lemmas/SatLex.lean)
shows that every graph can be relabelled to satisfy the row comparisons.
Lean checks the graph interpretation of every retained input clause and
the propagation steps leading to a contradiction. The certificates are
independent of the paper’s SAT archive.

## Reproducing the checks

Use the pinned Lean and Mathlib versions, Python 3.9 or later and Git.
From the repository root run

```bash
lake exe cache get
python3 tools/labels.py --check
python3 tools/cover.py --check
python3 tools/witnesses.py --check
python3 tools/sat/regenerate.py --check
python3 -B tools/census/verify.py tools/census/certificate.json
lake build
./scripts/check-statements.sh
./scripts/check-lemma.sh Solution $(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"])')
```

Omit `--check` on a generator to rewrite its output. The SAT generator
uses the solver bundled with Lean. For local
kernel replay use `./scripts/kernels-local.sh --con-ron-timeout 600`. On Linux with bubblewrap
available, use `./scripts/run-comparator.sh --skip-cache` for sandboxed comparison.

## Results in the paper

<!-- results-table:begin -->
| In the paper | Lean declaration | Status | Note |
|---|---|---|---|
| arXiv:2609.04686v1, Section 1, equation (1), elementary reformulation via f(k) | none | not formalized | We do not define f or state this equivalence in Lean. |
| arXiv:2609.04686v1, Theorem 2.1 (also abstract, introduction and Table 1), orders through 23 | `SmallGraphsPowerCycles.smallOrders` | partial | Every nonempty simple graph of minimum degree at least three on at most 16 vertices contains a 4- or 8-cycle. We do not formalize orders 17–23. |
| arXiv:2609.04686v1, Corollary 2.2, lower bound 24 and sharpness for avoiding 4 and 8 | `SmallGraphsPowerCycles.example24`<br>`SmallGraphsPowerCycles.smallOrders` | partial | We exhibit a cubic graph on 24 vertices with no 4- or 8-cycle. Every simple graph on 1 to 16 vertices with minimum degree at least three has a 4- or 8-cycle. The lower bound of 24 remains unproved here. |
| arXiv:2609.04686v1, Section 2.1, Table 1 caption, four-cycle bound | `SmallGraphsPowerCycles.belowTen` | proved | Every nonempty simple graph of minimum degree at least three on fewer than ten vertices has a 4-cycle. |
| arXiv:2609.04686v1, Section 2.1, existence of a labelling satisfying the lexicographic row constraints | `VerifiedSat.Lex.orderExists` | proved | Every simple graph on Fin n admits a labelling in which each earlier adjacency row is lexicographically at least each later one after omitting the two corresponding columns. This supporting lemma is used for orders 11–16 and is not a separately compared theorem. |
| arXiv:2609.04686v1, Section 2.1 validation runs and Remark 2.3, minimal-counterexample reductions | none | not formalized | We do not formalize the reported validation runs or the suggested reductions for extending the search. |
| arXiv:2609.04686v1, Lemma 3.2, window lemma | `SmallGraphsPowerCycles.cycleWindow` | adapted | For a cubic base, arbitrary internal graphs on a common label type and any attachment map, the expansion has a cycle of length n exactly when one copy has such a cycle or a simple base cycle has length n after adding the lengths of chosen simple paths between the attachments facing the previous and next base vertices at each visit. The statement does not identify the projection of a particular cycle. |
| arXiv:2609.04686v1, Section 3, H7 and H15 cycle spectra, avoidance of powers of two and terminal path lengths | `SmallGraphsPowerCycles.spectra` | proved | We determine all simple cycle lengths in H7 and H15 and all simple path lengths between each pair of terminals. Neither cycle spectrum contains a power of two. |
| arXiv:2609.04686v1, Section 3, H15 interval formula | `SmallGraphsPowerCycles.interval` | proved | Replace each vertex of a cubic base by H15, assigning the three incident edges bijectively to u, v and w. For a fixed base cycle of length ℓ with a visits through u, counting one link per edge and one simple internal path per visit gives exactly the integers from 6ℓ − 2a through 15ℓ. |
| arXiv:2609.04686v1, Proposition 4.1 (also abstract and introduction) | `SmallGraphsPowerCycles.original` | proved | In Exoo’s labelling as given by Garcia, the Tutte–Coxeter cycle 0–17–18–5–6–23–22–1–0 alternates chords and outer edges. Exoo’s expansion with u facing the chord, v the successor and w the predecessor contains a 32-cycle. We do not formalize the Appendix A isomorphism for other v and w choices. |
| arXiv:2609.04686v1, Theorem 4.2 (also abstract, introduction and Appendix A construction) | `SmallGraphsPowerCycles.repaired` | proved | With u facing the Appendix A choice and v then w assigned to the remaining neighbours in successor, predecessor, chord order, the H15 expansion of the Tutte–Coxeter graph is cubic on 450 vertices without 4-, 8-, 16- or 32-cycles, witnessing f(5) ≤ 450. |
| arXiv:2609.04686v1, Remark 4.3, G78 | `SmallGraphsPowerCycles.example78` | partial | There exists a cubic graph on 78 vertices with no cycle of length 4, 8 or 16. We do not prove its identification with Exoo’s drawing. |
| arXiv:2609.04686v1, Remark 4.3, G420, literal orientation and count of valid orientations, and proof of Proposition 4.1, all 144 Hamiltonian cycles | none | not formalized | The 420-vertex example, orientation claims and the claim about all 144 Hamiltonian cycles in the proof of Proposition 4.1 are outside the formal proof. |
| arXiv:2609.04686v1, Theorem 5.1 (also abstract and introduction), general bound and f(6) | `SmallGraphsPowerCycles.upperBound`<br>`SmallGraphsPowerCycles.boundSix` | adapted | For k ≥ 4, any nonempty finite cubic base of girth greater than 2^(k−2) admits a bijective H15 wiring. Every such wiring gives a cubic graph on 15 times as many vertices with no power-of-two cycle of length at most 2^k. The 2,048-vertex base gives f(6) ≤ 30,720, strengthening Garcia’s 32,640 bound. Lean verifies the graph properties but does not check the relabelling from the graph6 file of Exoo et al. |
| arXiv:2609.04686v1, Lemma 5.2, counting obstruction | `SmallGraphsPowerCycles.obstruction` | adapted | Let B be a finite cubic graph and C a finite set of tours of ℓ-cycles in B, with 13 ≤ ℓ ≤ 16. For each vertex v, let c(v) be a natural number bounded above by the number of tours in C using each edge at v. If (3ℓ − 33)·\|C\| < Σ_v c(v), every H15 expansion of B with a bijective assignment of the three ports at each vertex has a 64-cycle. We do not formalize the choice of one tour per cycle to recover the paper’s counts. |
| arXiv:2609.04686v1, Abstract and introduction, exclusion of bases of girth at most 13 | none | not formalized | We do not formalize the exclusion of all bases of girth at most 13. |
| arXiv:2609.04686v1, Section 5, exponent comparison, explicit numerical thresholds for 64, cage counts, AGL examples, edge counts and orientation tests | none | not formalized | We omit the separate numerical specializations and the example searches. |
| arXiv:2609.04686v1, Proposition 6.1 (also abstract and introduction), optimal order 78 and uniqueness of base | none | not formalized | The separate Python census in tools/census checks the restricted optimum and the base attaining it. The Lean existence statement alone does not certify library membership or minimality. |
| arXiv:2609.04686v1, Proposition 6.2, vertex and edge gadget censuses | none | not formalized | No classification of gadgets. |
| arXiv:2609.04686v1, Section 6, H7 prime path sets and proposed two-terminal obstruction route | none | not formalized | Other gadgets and the conditional construction are outside scope. |
| arXiv:2609.04686v1, Proposition 7.1, short even cycles through order 19 | `SmallGraphsPowerCycles.belowTen` | partial | Every simple graph on 1 to 9 vertices with minimum degree at least three has a 4-cycle. For orders 10–19 we do not formalize the conclusion that one of the lengths 4, 6, 10 or 12 must occur. |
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
The 2,048-vertex base uses a relabelling of [the graph6 data](https://github.com/AGT-Kulak/smallRegGirthGraphs/blob/main/genLifts/data/graphs/cage/n2048_k3_g17.g6)
from [Exoo and collaborators](https://arxiv.org/abs/2511.07247).
[The generator](tools/cover.py) records the source blob identifier.
Lean checks the required properties from the supplied tables.

David I. Goldstick maintains this formalization. AI assistance covered proof design,
implementation and statement review. See [CITATION.cff](CITATION.cff) for citation
information and [LICENSE](LICENSE) for the Apache 2.0 license.
