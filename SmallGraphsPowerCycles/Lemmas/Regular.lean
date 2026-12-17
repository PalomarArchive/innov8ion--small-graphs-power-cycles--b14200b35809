module

public import SmallGraphsPowerCycles.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

open scoped Classical in
/-- Every vertex of the Appendix A expansion has exactly three neighbours. -/
theorem cubic : (expansion true).IsRegularOfDegree 3 := by
  sorry

end SmallGraphsPowerCycles
