module

public import SmallGraphsPowerCycles.Defs

public section
namespace SmallGraphsPowerCycles

set_option synthInstance.maxSize 2048

/-- Neither result has hypotheses. As a sanity check, the original and
repaired graphs differ at the link between copies 0 and 1. -/
theorem repair_changes_link :
    (expansion true).Adj (0,14) (1,14) ∧ ¬ (expansion false).Adj (0,14) (1,14) := by
  unfold expansion
  simp only [SimpleGraph.fromRel_adj]
  decide +kernel

end SmallGraphsPowerCycles
