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

section

/-- Compute neighbours from both orientations of each edge. -/
private def near {V : Type} [DecidableEq V] (es : List (V × V)) (x : V) : List V :=
  (((es.filter fun e => e.1 == x).map Prod.snd) ++
    ((es.filter fun e => e.2 == x).map Prod.fst)).filter (fun y => x != y)

private theorem near_iff {V : Type} [DecidableEq V] (es : List (V × V)) (x y : V) :
    y ∈ near es x ↔ (SimpleGraph.fromRel fun a b => (a,b) ∈ es).Adj x y := by
  simp [near, List.mem_filter, List.mem_map, SimpleGraph.fromRel_adj, Prod.exists, and_assoc]
  grind

/-- Search for a walk of prescribed length. The list contains earlier arrivals
in reverse order. For a path, include the starting vertex in the initial list.
For a cycle, start with an empty list to allow a final return. -/
private def reaches {V : Type} [DecidableEq V] (es : List (V × V)) (y : V) :
    ℕ → V → List V → Bool
  | 0, x, _ => x == y
  | n+1, x, seen => (near es x).any fun z =>
      decide (z ∉ seen) && reaches es y n z (z :: seen)

private theorem support_front {V : Type} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    x :: p.support.tail = p.support := by
  cases p <;> rfl

private theorem gather {V : Type} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (seen : List V) :
    p.support.reverse ++ seen = p.support.tail.reverse ++ x :: seen := by
  rw [← support_front p, List.reverse_cons, List.append_assoc]
  rfl

private theorem reaches_iff {V : Type} [DecidableEq V] (es : List (V × V))
    (x y : V) (n : ℕ) (seen : List V) (hs : seen.Nodup) :
    reaches es y n x seen = true ↔
      ∃ p : (SimpleGraph.fromRel fun a b => (a,b) ∈ es).Walk x y, p.length = n ∧
        (p.support.tail.reverse ++ seen).Nodup := by
  induction n generalizing x seen with
  | zero =>
    rw [reaches, beq_iff_eq]
    constructor
    · rintro rfl
      exact ⟨.nil, rfl, hs⟩
    · rintro ⟨p, hp, _⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ n ih =>
    rw [reaches, List.any_eq_true]
    simp only [near_iff, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨z,hxz,hn,h⟩
      obtain ⟨q,hq,hd⟩ := (ih z (z :: seen) (List.nodup_cons.mpr ⟨hn, hs⟩)).mp h
      refine ⟨.cons hxz q, by rw [length_cons, hq], ?_⟩
      rwa [support_cons, List.tail_cons, gather]
    · rintro ⟨p,hp,hd⟩
      cases p with
      | nil => simp at hp
      | @cons x z y hxz q =>
        rw [support_cons, List.tail_cons, gather] at hd
        have h := hd.of_append_right
        exact ⟨z,hxz,(List.nodup_cons.mp h).1,(ih z (z :: seen) h).mpr
          ⟨q, by simpa using hp, hd⟩⟩

private def cycleAt {m : ℕ} (es : List (Fin m × Fin m)) (n : ℕ) : Bool :=
  Nat.ble 3 n && (List.finRange m).any (fun x => reaches es x n x [])

private theorem cycleAt_iff {m : ℕ} (es : List (Fin m × Fin m)) (n : ℕ) :
    cycleAt es n = true ↔ hasCycle (SimpleGraph.fromRel fun a b => (a,b) ∈ es) n := by
  simp only [cycleAt, Bool.and_eq_true, Nat.ble_eq, List.any_eq_true]
  constructor
  · rintro ⟨hn,x,_,h⟩
    obtain ⟨p,hp,hd⟩ := (reaches_iff es x x n [] (by simp)).mp h
    refine ⟨x,p,isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, hp⟩
    rw [isPath_def, support_tail_of_not_nil p (not_nil_iff_lt_length.mpr (by omega))]
    simpa using hd
  · rintro ⟨x,p,hp,rfl⟩
    exact ⟨(isCycle_iff_isPath_tail_and_le_length.mp hp).2, x, List.mem_finRange _,
      (reaches_iff es x x p.length [] (by simp)).mpr ⟨p, rfl, by simpa using hp.support_nodup⟩⟩

private theorem cycleSpectrum {m : ℕ} (es : List (Fin m × Fin m))
    (P : ℕ → Prop) (bound : ∀ n, P n → n ≤ m)
    (check : ∀ i : Fin (m + 1), cycleAt es i.val = true ↔ P i.val) (n : ℕ) :
    hasCycle (SimpleGraph.fromRel fun a b => (a,b) ∈ es) n ↔ P n := by
  by_cases h : n ≤ m
  · exact (cycleAt_iff es n).symm.trans (check ⟨n, Nat.lt_succ_of_le h⟩)
  · constructor
    · rintro ⟨_,p,hp,rfl⟩
      exact (h (by simpa using hp.length_le_natCard)).elim
    · exact fun hn => (h (bound n hn)).elim

private theorem pathInterval {m : ℕ} (es : List (Fin m × Fin m)) (x y : Fin m)
    (lo : ℕ) (check : ∀ i : Fin m, reaches es y i.val x [x] = true ↔ lo ≤ i.val)
    (n : ℕ) : hasPathLength (SimpleGraph.fromRel fun a b => (a,b) ∈ es) x y n ↔
      lo ≤ n ∧ n ≤ m - 1 := by
  have step := reaches_iff es x y n [x] (by simp)
  simp only [← List.reverse_cons, support_front, List.nodup_reverse] at step
  constructor
  · rintro ⟨p,hp,rfl⟩
    have h : p.length < m := by simpa using hp.length_lt
    exact ⟨(check ⟨_,h⟩).mp (step.mpr ⟨p,rfl,(isPath_def p).mp hp⟩), by omega⟩
  · rintro ⟨hlo,hhi⟩
    have hm := x.isLt
    obtain ⟨p,hp,hd⟩ := step.mp ((check ⟨n,by omega⟩).mpr hlo)
    exact ⟨p,(isPath_def p).mpr hd,hp⟩

private def sevenEdges : List (Fin 7 × Fin 7) :=
  [(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)]

private theorem sevenCycles : ∀ i : Fin 8,
    cycleAt sevenEdges i.val = true ↔ i.val = 3 ∨ 5 ≤ i.val ∧ i.val ≤ 7 := by
  decide +kernel

private theorem fifteenCycles : ∀ i : Fin 16,
    cycleAt inside i.val = true ↔ i.val = 3 ∨ 5 ≤ i.val ∧ i.val ≤ 7 ∨
      9 ≤ i.val ∧ i.val ≤ 15 := by
  decide +kernel

end

/-- Section 3. All cycle lengths and terminal path lengths for H₇ and H₁₅. -/
theorem gadgetSpectra (n : ℕ) :
    (hasCycle seven n ↔ n = 3 ∨ 5 ≤ n ∧ n ≤ 7) ∧
    (hasCycle fifteen n ↔ n = 3 ∨ 5 ≤ n ∧ n ≤ 7 ∨ 9 ≤ n ∧ n ≤ 15) ∧
    (hasPathLength seven 0 1 n ↔ 2 ≤ n ∧ n ≤ 6) ∧
    (hasPathLength seven 0 2 n ↔ 2 ≤ n ∧ n ≤ 6) ∧
    (hasPathLength seven 1 2 n ↔ 3 ≤ n ∧ n ≤ 6) ∧
    (hasPathLength fifteen 14 7 n ↔ 3 ≤ n ∧ n ≤ 14) ∧
    (hasPathLength fifteen 14 0 n ↔ 3 ≤ n ∧ n ≤ 14) ∧
    (hasPathLength fifteen 7 0 n ↔ 5 ≤ n ∧ n ≤ 14) := by
  refine ⟨cycleSpectrum sevenEdges (fun i => i = 3 ∨ 5 ≤ i ∧ i ≤ 7)
    (by intro i; omega) sevenCycles n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cycleSpectrum inside (fun i => i = 3 ∨ 5 ≤ i ∧ i ≤ 7 ∨ 9 ≤ i ∧ i ≤ 15)
      (by intro i; omega) fifteenCycles n
  · exact pathInterval sevenEdges 0 1 2 (by decide +kernel) n
  · exact pathInterval sevenEdges 0 2 2 (by decide +kernel) n
  · exact pathInterval sevenEdges 1 2 3 (by decide +kernel) n
  · exact pathInterval inside 14 7 3 (by decide +kernel) n
  · exact pathInterval inside 14 0 3 (by decide +kernel) n
  · exact pathInterval inside 7 0 5 (by decide +kernel) n

end SmallGraphsPowerCycles
