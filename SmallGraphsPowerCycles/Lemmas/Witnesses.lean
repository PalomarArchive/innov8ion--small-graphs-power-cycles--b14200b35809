module

public import SmallGraphsPowerCycles.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

open scoped Classical in
theorem witness24 : ∃ G : SimpleGraph (Fin 24), G.IsRegularOfDegree 3 ∧
    ¬ hasCycle G 4 ∧ ¬ hasCycle G 8 := by
  sorry

open scoped Classical in
theorem witness78 : ∃ G : SimpleGraph (Fin 78), G.IsRegularOfDegree 3 ∧
    ¬ hasCycle G 4 ∧ ¬ hasCycle G 8 ∧ ¬ hasCycle G 16 := by
  sorry

end SmallGraphsPowerCycles
