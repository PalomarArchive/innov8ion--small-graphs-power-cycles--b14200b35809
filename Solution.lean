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

end SmallGraphsPowerCycles
