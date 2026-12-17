module

public import SmallGraphsPowerCycles.Lemmas.Bounds

public section
namespace SmallGraphsPowerCycles

set_option synthInstance.maxSize 2048

/-- Neither Section 4 result has hypotheses. As a sanity check, the original and
repaired graphs differ at the link between copies 0 and 1. -/
theorem repair_changes_link :
    (expansion true).Adj (0,14) (1,14) ∧ ¬ (expansion false).Adj (0,14) (1,14) := by
  unfold expansion
  simp only [SimpleGraph.fromRel_adj]
  decide +kernel


open SimpleGraph SimpleGraph.Walk
open scoped Classical

/-- The complete graph on four vertices meets both small-order hypotheses. -/
theorem smallSanity : 0 < 4 ∧ 4 ≤ 9 ∧ 4 ≤ 10 ∧
    ∀ v, 3 ≤ (⊤ : SimpleGraph (Fin 4)).degree v := by
  exact ⟨by decide, by decide, by decide, fun v => le_of_eq (IsRegularOfDegree.top v).symm⟩

/-- The explicit 2048-vertex base meets the full girth hypothesis at k = 6.
It also supplies a cubic base and a wiring for the window construction. -/
theorem girthSanity : ∃ B : SimpleGraph (Fin 2048), B.IsRegularOfDegree 3 ∧
    (∀ x (p : B.Walk x x), p.IsCycle → 2^(6-2) < p.length) ∧ ∃ P, Wiring B P := by
  obtain ⟨B,h,hg⟩ := largeBase
  exact ⟨B,h,hg,existsWiring B h⟩

section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

-- The three perfect matchings have offsets 0, 1 and 2 modulo seven.
private def M (x y : Fin 14) : Prop :=
  x.val < 7 ∧ 7 ≤ y.val ∧ (y.val + 7 - x.val) % 7 < 3

private def B₀ : SimpleGraph (Fin 14) := .fromRel M

private local instance : DecidableRel B₀.Adj := fun x y => by
  change Decidable (x ≠ y ∧ (M x y ∨ M y x))
  unfold M
  infer_instance

private theorem regular₀ : B₀.IsRegularOfDegree 3 := by
  change ∀ x, B₀.degree x = 3
  decide +kernel

private def q0 : B₀.Walk 7 0 :=
  ofSupport ([7, 6, 13, 5, 12, 4, 11, 3, 10, 2, 9, 1, 8, 0] : List (Fin 14)) (by decide) (by decide +kernel)

private def t0 := turns q0 0 7

private theorem visit0 : Tour B₀ 14 t0 := by
  let h : B₀.Adj 0 7 := by decide +kernel
  refine ⟨_,_,h,q0,?_,rfl,rfl⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  rw [isPath_def]
  unfold h
  exact ⟨by decide +kernel, by decide +kernel⟩

private def q1 : B₀.Walk 8 0 :=
  ofSupport ([8, 6, 7, 5, 13, 4, 12, 3, 11, 2, 10, 1, 9, 0] : List (Fin 14)) (by decide) (by decide +kernel)

private def t1 := turns q1 0 8

private theorem visit1 : Tour B₀ 14 t1 := by
  let h : B₀.Adj 0 8 := by decide +kernel
  refine ⟨_,_,h,q1,?_,rfl,rfl⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  rw [isPath_def]
  unfold h
  exact ⟨by decide +kernel, by decide +kernel⟩

private def q2 : B₀.Walk 7 0 :=
  ofSupport ([7, 5, 12, 3, 10, 1, 8, 6, 13, 4, 11, 2, 9, 0] : List (Fin 14)) (by decide) (by decide +kernel)

private def t2 := turns q2 0 7

private theorem visit2 : Tour B₀ 14 t2 := by
  let h : B₀.Adj 0 7 := by decide +kernel
  refine ⟨_,_,h,q2,?_,rfl,rfl⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  rw [isPath_def]
  unfold h
  exact ⟨by decide +kernel, by decide +kernel⟩


private def family : Finset (List (Fin 14 × Fin 14 × Fin 14)) := {t0,t1,t2}

private def count (v w : Fin 14) (ts : List (Fin 14 × Fin 14 × Fin 14)) : ℕ :=
  (ts.map fun t => if t.2.1 = v ∧ (t.1 = w ∨ t.2.2 = w) then 1 else 0).sum

private theorem counts : ∀ v w, B₀.Adj v w → 2 ≤ ∑ t ∈ family, count v w t := by
  decide +kernel

end

section
/-- Three Hamilton cycles on a 14-vertex cubic bipartite graph cover every
edge twice. They supply both a cycle for the interval and the full counting
hypotheses at length 14, where 9 times 3 is strictly below 14 times 2. -/
theorem countingSanity :
    ∃ (B : SimpleGraph (Fin 14)) (P : Fin 14 → Fin 14 → Fin 15)
      (C : Finset (List (Fin 14 × Fin 14 × Fin 14))),
      B.IsRegularOfDegree 3 ∧ Wiring B P ∧ (∀ t ∈ C, Tour B 14 t) ∧
      (∀ v w, B.Adj v w → 2 ≤ ∑ t ∈ C, incidences v w t) ∧
      (3*14-33) * C.card < ∑ _v : Fin 14, (2 : ℕ) := by
  have hr : B₀.IsRegularOfDegree 3 := by convert regular₀ using 1
  obtain ⟨P,hP⟩ := existsWiring B₀ hr
  refine ⟨B₀,P,family,hr,hP,?_,?_,?_⟩
  · simp only [family, Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl)
    · exact visit0
    · exact visit1
    · exact visit2
  · have he : ∀ v w : Fin 14, incidences v w = count v w := by
      intro v w
      funext ts
      unfold incidences count
      congr 2
      funext t
      split <;> simp_all
    simp_rw [he]
    exact counts
  · decide +kernel
end

end SmallGraphsPowerCycles
