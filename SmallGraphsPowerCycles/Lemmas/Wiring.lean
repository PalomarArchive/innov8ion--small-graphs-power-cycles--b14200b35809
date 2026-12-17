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
/-- At each vertex of a cubic base, choose a bijection onto the terminals. -/
theorem existsWiring {V : Type} [Fintype V] (B : SimpleGraph V)
    (hB : B.IsRegularOfDegree 3) : ∃ P, Wiring B P := by
  let T : Finset (Fin 15) := {14,7,0}
  have hT : T.card = 3 := by decide
  let e (x : V) : B.neighborSet x ≃ ↥T :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, card_neighborSet_eq_degree, hT, hB x])
  let f := fun (x y : V) => if h : y ∈ B.neighborSet x then (e x ⟨y,h⟩).val else 0
  have hf (x y : V) (h : y ∈ B.neighborSet x) : f x y = (e x ⟨y,h⟩).val := by
    simp only [f, dite_eq_left h]
  refine ⟨f, ?_⟩
  intro x
  have ht : (↑T : Set (Fin 15)) = {14,7,0} := by ext; simp [T]
  rw [← ht]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [hf x y hy]
    exact (e x ⟨y,hy⟩).property
  · intro y hy z hz he
    rw [hf x y hy, hf x z hz] at he
    exact congrArg Subtype.val ((e x).injective (Subtype.ext he))
  · intro a ha
    obtain ⟨⟨y,hy⟩,he⟩ := (e x).surjective ⟨a,ha⟩
    exact ⟨y,hy,(hf x y hy).trans (congrArg Subtype.val he)⟩

private def withinCopy (a : Fin 15) : Finset (Fin 15) :=
  Finset.univ.filter fun b => a ≠ b ∧ ((a,b) ∈ inside ∨ (b,a) ∈ inside)

private theorem mem_withinCopy (a b : Fin 15) : b ∈ withinCopy a ↔ fifteen.Adj a b := by
  simp [withinCopy, fifteen, SimpleGraph.fromRel_adj]

private theorem count_withinCopy : ∀ a : Fin 15,
    (withinCopy a).card = if a = 14 ∨ a = 7 ∨ a = 0 then 2 else 3 := by
  decide +kernel

open scoped Classical in
/-- A valid wiring gives each terminal exactly one external neighbour.
The remaining vertices already have three internal neighbours. -/
theorem wireCubic {V : Type} [Fintype V] (B : SimpleGraph V)
    (P : V → V → Fin 15) (hP : Wiring B P) :
    (replaceGraph B (fun _ => fifteen) P).IsRegularOfDegree 3 := by
  rintro ⟨x,a⟩
  let G := replaceGraph B (fun _ => fifteen) P
  let push : Fin 15 ↪ V × Fin 15 := ⟨fun b => (x,b), fun _ _ h => congrArg Prod.snd h⟩
  let S := (withinCopy a).map push
  have hS (y : V) (b : Fin 15) : (y,b) ∈ S ↔ x = y ∧ fifteen.Adj a b := by
    rw [Finset.mem_map]
    change (∃ c ∈ withinCopy a, (x,c) = (y,b)) ↔ _
    simp [mem_withinCopy, and_comm]
  have hd : S.card = if a = 14 ∨ a = 7 ∨ a = 0 then 2 else 3 := by
    simp only [S, Finset.card_map, count_withinCopy]
  have hG (y : V) (b : Fin 15) :
      (y,b) ∈ G.neighborFinset (x,a) ↔
        (y,b) ∈ S ∨ (B.Adj x y ∧ a = P x y ∧ b = P y x) := by
    rw [mem_neighborFinset, hS]
    rfl
  change G.degree (x,a) = 3
  rw [← card_neighborFinset_eq_degree]
  by_cases ha : a ∈ ({14,7,0} : Set (Fin 15))
  · obtain ⟨y,hy,he⟩ := (hP x).surjOn ha
    have hadj := (B.mem_neighborSet x y).mp hy
    have hn : (y,P y x) ∉ S := fun h => hadj.ne ((hS y _).mp h).1
    have E : G.neighborFinset (x,a) = insert (y,P y x) S := by
      ext ⟨z,b⟩
      rw [hG, Finset.mem_insert]
      constructor
      · rintro (h | ⟨hz,ha',hb⟩)
        · exact Or.inr h
        · have : y = z := (hP x).injOn hy ((B.mem_neighborSet x z).mpr hz) (he.trans ha')
          subst z
          exact Or.inl (Prod.ext rfl hb)
      · rintro (h | h)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          exact Or.inr ⟨hadj,he.symm,rfl⟩
        · exact Or.inl h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rw [E, Finset.card_insert_of_notMem hn, hd, ite_eq_left ha]
  · have E : G.neighborFinset (x,a) = S := by
      ext ⟨y,b⟩
      rw [hG]
      refine or_iff_left ?_
      rintro ⟨hy,he,_⟩
      exact ha (he.symm ▸ (hP x).mapsTo ((B.mem_neighborSet x y).mpr hy))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rw [E,hd,ite_eq_right ha]

end SmallGraphsPowerCycles
