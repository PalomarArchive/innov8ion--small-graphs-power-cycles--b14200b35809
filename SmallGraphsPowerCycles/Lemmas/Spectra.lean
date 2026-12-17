module

public import SmallGraphsPowerCycles.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

@[expose] def seven : SimpleGraph (Fin 7) :=
  .fromRel fun a b => (a,b) ∈ ([(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)] :
    List (Fin 7 × Fin 7))

@[expose] def fifteen : SimpleGraph (Fin 15) :=
  .fromRel fun a b => (a,b) ∈ inside

@[expose] def hasPathLength {V : Type} (G : SimpleGraph V) (x y : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length = n

theorem gadgetSpectra (n : ℕ) :
    (hasCycle seven n ↔ n = 3 ∨ 5 ≤ n ∧ n ≤ 7) ∧
    (hasCycle fifteen n ↔ n = 3 ∨ 5 ≤ n ∧ n ≤ 7 ∨ 9 ≤ n ∧ n ≤ 15) ∧
    (hasPathLength seven 0 1 n ↔ 2 ≤ n ∧ n ≤ 6) ∧
    (hasPathLength seven 0 2 n ↔ 2 ≤ n ∧ n ≤ 6) ∧
    (hasPathLength seven 1 2 n ↔ 3 ≤ n ∧ n ≤ 6) ∧
    (hasPathLength fifteen 14 7 n ↔ 3 ≤ n ∧ n ≤ 14) ∧
    (hasPathLength fifteen 14 0 n ↔ 3 ≤ n ∧ n ≤ 14) ∧
    (hasPathLength fifteen 7 0 n ↔ 5 ≤ n ∧ n ≤ 14) := by
  sorry

end SmallGraphsPowerCycles
