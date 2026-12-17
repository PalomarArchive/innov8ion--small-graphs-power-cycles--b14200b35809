# Small orders in Section 2

For every nonempty simple graph of minimum degree at least three, Lean proves
that orders 1–9 force a 4-cycle and orders 1–16 force a 4- or 8-cycle.
Consequently, a nonempty simple graph of minimum degree at least three
with neither a 4-cycle nor an 8-cycle has at least 17 vertices. The proof
does not cover orders 17–23 of Theorem 2.1.

From the paper root run

```sh
python3 tools/sat/regenerate.py --check
```

This regenerates SatProof.lean and all the Order files in SatData in a
temporary directory and compares them byte for byte. Omit `--check` to
rewrite generated files. Use Python 3.9 or later and the pinned Lean
toolchain. The generator calls its bundled CaDiCaL. Solver changes can
alter the certificates. The Lean build reads the committed proof files
and does not run a solver.

## From graphs to clauses

For orders 4–10, SatBridge labels one vertex 0 and three neighbours 1, 2, 3.
At order 10, vertex 1 must have a neighbour outside those four unless
0,2,1,3,0 is a four-cycle. Give such a neighbour label 4. The minimum
degree hypothesis rules out orders 1–3 directly.

For orders 11–16, SatLex proves that every graph admits a labelling with
lexicographically ordered adjacency rows. Choose a permutation maximizing
the adjacency matrix in row order. If two rows are out of order after
skipping their own columns, interchanging their labels increases the matrix.
The proof compares every pair. The generator uses only adjacent rows.

SatOrderedInput interprets the edge variables and the auxiliary variables
for earlier differences between rows. SatOrdered checks that each retained
input follows from the graph assumptions under this labelling. For the
degree clauses, a vertex must have a neighbour outside each excluded
pair. Every cycle blocker describes concrete edges on distinct vertices.
The generator adds up to 400 eight-cycle blockers per satisfying model.
It need not enumerate every possible cycle.

## Checking the contradiction

The generator keeps the dependencies of the empty clause. SatRup checks
positive reverse unit propagation hints against earlier clauses.
For orders 11–16, ordered.py packs clause masks into a lookup tree and
splits the derivation into small batches. Three import chains bound the
number of concurrent propagation modules. Each order has a checked
refutation and a separate proof connecting the retained clauses to graphs.
Rejection tests include an empty input and a self-reference at each of
these orders.

SatCaption and SatCombined handle the smaller cases. SatSixteen combines
them with orders 11–16. The solver, generator and Garcia’s archived
certificates supply no axioms.

The optional `--all-pairs` mode of study.py is an experiment only.
The committed proofs use the default adjacent comparisons for orders 11–16.
