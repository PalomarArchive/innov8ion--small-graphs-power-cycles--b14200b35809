# Garcia Proposition 6.1 computational cross-check

Run from this folder with Python 3.9+ and assertions enabled.

```sh
python3 -B census.py certificate.json
python3 -B verify.py certificate.json
python3 -B test_certificate.py
```

No dependencies beyond the Python standard library. These are exact finite experiments. A Lean proof of the reductions and checker is still needed. The generator checks all solutions by finite path-length sumsets. The independent verifier checks only the stated optimum, uniqueness of the base and one explicit 78-vertex witness, with no reliance on the solution counts or completeness of the listed cycles.

## Why the coverage works

Use nonempty finite simple undirected cubic bases with no four-cycle, as in Section 6. The empty graph must be excluded. The handshake lemma gives even order, and degree three requires at least four vertices. Number each base in breadth-first discovery order, restarting at an undiscovered vertex if a component ends. Every base admits such a numbering. After earlier rows of the upper triangle are fixed, complete row i to degree three by picking any set of later neighbours, requiring that newly discovered vertices receive consecutive fresh labels. Partial degrees above three and two vertices with two distinct common neighbours are impossible. The two scripts implement this independently. The verifier compares the resulting set to the graphs obtained by applying the supplied vertex permutations to the representatives. No canonical labelling theorem or uniqueness of the representatives is needed for coverage.

A size tree splits the next vertex into sizes 1, 3 and 7. The size-7 branch covers H7 in every orientation as well as H7 prime. Each order leaf (zero) rules out the chosen upper threshold even with bare vertices elsewhere. Other leaves name one cycle (one-based index) or several (zero-based cuts). Validate each named cycle directly.

For a cycle of length L the largest realizable length is L plus the sum of (size minus one) over its vertices. Use only assigned vertices to lower-bound this maximum. Let k be the largest forbidden length among 4, 8 and 16 no greater than that bound. By the consecutive intervals in the gadget library and the lifting direction of the window lemma, the minimum must exceed k. Sum k+1 over the listed cycles. To upper-bound the sum of minima, include the base lengths and add 0 for every bare visit, 1 per triangle, at most 3 per unassigned visit and 2 per seven-vertex visit. The only extra is one for a visit to H7 whose distinguished edge is off the cycle. Each assigned size-7 vertex can contribute at most the largest of the three off-edge multiplicities across those cycles. The resulting strict contradiction certifies the leaf. This reduction requires only the lifting direction of the lemma. The verifier checks the 78-vertex witness by constructing the graph and exhaustively traversing simple paths up to length 16.

The Exoo representative is explicitly matched by permutation to a Petersen graph with one vertex replaced by a triangle. Its tree excludes orders up to 77. All other trees exclude orders up to 78. The paper's remark about arbitrary base four-cycles is not needed. A four-cycle with one triangle and three bare vertices has interval [5,6], so its own window need not contain any forbidden length.

## Results

The generator gives 58 and 528 BFS-labelled graphs on 10 and 12 vertices, grouped into 3 and 8 isomorphism types, respectively. Of 398 size profiles surviving the individual-cycle tests, the valid assignments have order 78 on representative 10 (48 choices), or order 84 on representatives 7 and 11 (208 and 96 choices). Labels are fixed within each representative. The orientation counts distinguish H7 by its u-edge only and count H7 prime as one option. These are counts of assignments, not isomorphism classes of expansions.
