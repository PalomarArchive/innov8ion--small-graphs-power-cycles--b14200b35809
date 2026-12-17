module

public import SmallGraphsPowerCycles.Basic
public import SmallGraphsPowerCycles.Lemmas.CoverData
public import Mathlib.Combinatorics.SimpleGraph.Girth

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

open scoped Classical in
theorem largeBase : ∃ B : SimpleGraph (Fin 2048), B.IsRegularOfDegree 3 ∧
    ∀ v (p : B.Walk v v), p.IsCycle → 17 ≤ p.length := by
  sorry

end SmallGraphsPowerCycles
