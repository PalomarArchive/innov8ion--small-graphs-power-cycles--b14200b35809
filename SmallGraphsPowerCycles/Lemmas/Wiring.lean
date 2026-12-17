module

public import SmallGraphsPowerCycles.Lemmas.Window
public import SmallGraphsPowerCycles.Lemmas.Spectra

public section
namespace SmallGraphsPowerCycles
open SimpleGraph

/-- The three incident edges at a base vertex use the three distinct terminals. -/
@[expose] def Wiring {V : Type} (B : SimpleGraph V) (P : V → V → Fin 15) : Prop :=
  ∀ x, Set.BijOn (P x) (B.neighborSet x) ({14,7,0} : Set (Fin 15))

open scoped Classical in
theorem existsWiring {V : Type} [Fintype V] (B : SimpleGraph V)
    (hB : B.IsRegularOfDegree 3) : ∃ P, Wiring B P := by
  sorry

open scoped Classical in
theorem wireCubic {V : Type} [Fintype V] (B : SimpleGraph V)
    (P : V → V → Fin 15) (hP : Wiring B P) :
    (replaceGraph B (fun _ => fifteen) P).IsRegularOfDegree 3 := by
  sorry

end SmallGraphsPowerCycles
