module

public import SmallGraphsPowerCycles.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

/-- A cycle using no link is internal to one H₁₅. -/
theorem internalSafe {x : Fin 30 × Fin 15} (p : (expansion true).Walk x x)
    (hp : p.IsCycle)
    (hn : ∀ e ∈ links true, s(e.1,e.2) ∉ p.edges) :
    p.length ≠ 4 ∧ p.length ≠ 8 ∧ p.length ≠ 16 ∧ p.length ≠ 32 := by
  sorry

end SmallGraphsPowerCycles
