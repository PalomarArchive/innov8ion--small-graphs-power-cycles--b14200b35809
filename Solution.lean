module

public import SmallGraphsPowerCycles

public section
namespace SmallGraphsPowerCycles

/-- Proposition 4.1. The displayed base cycle alternates between the listed
chords and outer edges. The original expansion contains a 32-cycle. -/
theorem original :
    (∃ p : base.Walk 0 0, p.IsCycle ∧ p.length = 8 ∧
      p.support = [0,17,18,5,6,23,22,1,0]) ∧
    (17,0) ∈ chords ∧ (17,18) ∈ outer ∧
    (5,18) ∈ chords ∧ (5,6) ∈ outer ∧
    (23,6) ∈ chords ∧ (22,23) ∈ outer ∧
    (22,1) ∈ chords ∧ (0,1) ∈ outer ∧
    hasCycle (expansion false) 32 := by
  exact originalWitness

open scoped Classical in
/-- Theorem 4.2. The specific Appendix A expansion witnesses f(5) ≤ 450. -/
theorem repaired :
    Fintype.card (Fin 30 × Fin 15) = 450 ∧
    (expansion true).IsRegularOfDegree 3 ∧
    ¬ hasCycle (expansion true) 4 ∧ ¬ hasCycle (expansion true) 8 ∧
    ¬ hasCycle (expansion true) 16 ∧ ¬ hasCycle (expansion true) 32 := by
  have safe : ∀ n : ℕ, n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 → ¬hasCycle (expansion true) n := by
    rintro n hn ⟨x, p, hp, rfl⟩
    by_cases hex : ∃ e ∈ links true, s(e.1,e.2) ∈ p.edges
    · obtain ⟨e, hm, he⟩ := hex
      have := externalLong p hp e hm he
      omega
    · push Not at hex
      have := internalSafe p hp hex
      omega
  exact ⟨by simp, cubic, safe 4 (by decide), safe 8 (by decide),
    safe 16 (by decide), safe 32 (by decide)⟩

open SimpleGraph SimpleGraph.Walk

open scoped Classical

/-- The four-cycle assertion from Table 1 for nonempty graphs. -/
theorem belowTen (n : ℕ) (hp : 0 < n) (hn : n ≤ 9)
    (G : SimpleGraph (Fin n)) (hd : ∀ v, 3 ≤ G.degree v) : hasCycle G 4 := by
  exact VerifiedSat.throughNine n hp hn G hd

/-- Theorem 2.1 for nonempty graphs through order sixteen. -/
theorem smallOrders (n : ℕ) (hp : 0 < n) (hn : n ≤ 16)
    (G : SimpleGraph (Fin n)) (hd : ∀ v, 3 ≤ G.degree v) : hasCycle G 4 ∨ hasCycle G 8 := by
  exact VerifiedSat.throughSixteen n hp hn G hd

theorem example24 : ∃ G : SimpleGraph (Fin 24), G.IsRegularOfDegree 3 ∧
    ¬ hasCycle G 4 ∧ ¬ hasCycle G 8 := by
  exact witness24

theorem example78 : ∃ G : SimpleGraph (Fin 78), G.IsRegularOfDegree 3 ∧
    ¬ hasCycle G 4 ∧ ¬ hasCycle G 8 ∧ ¬ hasCycle G 16 := by
  exact witness78

/-- All cycle lengths and all three terminal path spectra for both gadgets. -/
theorem spectra (n : ℕ) :
    (hasCycle seven n ↔ n = 3 ∨ 5 ≤ n ∧ n ≤ 7) ∧
    (hasCycle fifteen n ↔ n = 3 ∨ 5 ≤ n ∧ n ≤ 7 ∨ 9 ≤ n ∧ n ≤ 15) ∧
    (hasPathLength seven 0 1 n ↔ 2 ≤ n ∧ n ≤ 6) ∧
    (hasPathLength seven 0 2 n ↔ 2 ≤ n ∧ n ≤ 6) ∧
    (hasPathLength seven 1 2 n ↔ 3 ≤ n ∧ n ≤ 6) ∧
    (hasPathLength fifteen 14 7 n ↔ 3 ≤ n ∧ n ≤ 14) ∧
    (hasPathLength fifteen 14 0 n ↔ 3 ≤ n ∧ n ≤ 14) ∧
    (hasPathLength fifteen 7 0 n ↔ 5 ≤ n ∧ n ≤ 14) := by
  exact gadgetSpectra n

/-- Lemma 3.2 in its cycle-length form, allowing arbitrary internal graphs. -/
theorem cycleWindow {V W : Type} (B : SimpleGraph V) [B.LocallyFinite]
    (H : V → SimpleGraph W) (P : V → V → W) (hB : B.IsRegularOfDegree 3) (n : ℕ) :
    hasCycle (replaceGraph B H P) n ↔ (∃ x, hasCycle (H x) n) ∨ window B H P n := by
  exact windowLemma B H P hB n

/-- The interval of lengths over one fixed cycle. The cut edge adds one to m. -/
theorem interval {V : Type} (B : SimpleGraph V) (P : V → V → Fin 15) (hP : Wiring B P)
    {x y : V} (e : B.Adj y x) (q : B.Walk x y) (hc : (q.cons e).IsCycle) (m : ℕ) :
    pathSum (fun _ => fifteen) P q (P x y) (P y x) m ↔
      4 * (q.length + 1) ≤ m + 1 ∧
      6 * (q.length + 1) ≤ m + 1 + 2 * uCount P (turns q y x) ∧
      m + 1 ≤ 15 * (q.length + 1) := by
  exact pathInterval hP q ((cons_isCycle_iff _ _).mp hc).1 e.symm e
    (by rw [Sym2.eq_swap]; exact ((cons_isCycle_iff _ _).mp hc).2)
    ((cons_isCycle_iff _ _).mp hc).2 (fun eq => (e.ne eq.symm).elim) m

/-- Theorem 5.1 for every supplied base, with existence of a wiring. -/
theorem upperBound {V : Type} [Fintype V] [Nonempty V] (B : SimpleGraph V)
    (hB : B.IsRegularOfDegree 3) (k : ℕ) (hk : 4 ≤ k)
    (hg : ∀ x (p : B.Walk x x), p.IsCycle → 2^(k-2) < p.length) :
    Fintype.card (V × Fin 15) = 15 * Fintype.card V ∧
    (∃ P, Wiring B P) ∧ ∀ P, Wiring B P → Avoids (replaceGraph B (fun _ => fifteen) P) k := by
  exact ⟨by simp [Nat.mul_comm], existsWiring B hB, fun _ hP => expansionBound hB hP hk hg⟩

/-- A cubic graph on 30,720 vertices witnessing f(6) ≤ 30,720. -/
theorem boundSix :
    Fintype.card (Fin 2048 × Fin 15) = 30720 ∧
    ∃ G : SimpleGraph (Fin 2048 × Fin 15), Avoids G 6 := by
  exact order30720

/-- Lemma 5.2 for any finite set of tours and lower bounds on edge counts. -/
theorem obstruction {V : Type} {B : SimpleGraph V} {P : V → V → Fin 15}
    [Fintype V] (hB : B.IsRegularOfDegree 3) (hP : Wiring B P)
    (l : ℕ) (hl : 13 ≤ l) (hl' : l ≤ 16)
    (C : Finset (List (V × V × V))) (ht : ∀ t ∈ C, Tour B l t)
    (c : V → ℕ) (hc : ∀ v w, B.Adj v w → c v ≤ ∑ t ∈ C, incidences v w t)
    (hlarge : (3*l - 33) * C.card < ∑ v, c v) :
    hasCycle (replaceGraph B (fun _ => fifteen) P) 64 := by
  exact countingObstruction hB hP l hl hl' C ht c hc hlarge

end SmallGraphsPowerCycles
