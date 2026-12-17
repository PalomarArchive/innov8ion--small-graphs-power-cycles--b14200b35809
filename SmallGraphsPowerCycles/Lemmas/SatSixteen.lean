module
public import SmallGraphsPowerCycles.Lemmas.SatCaption
public import SmallGraphsPowerCycles.Lemmas.SatData.Order11
public import SmallGraphsPowerCycles.Lemmas.SatData.Order12
public import SmallGraphsPowerCycles.Lemmas.SatData.Order13
public import SmallGraphsPowerCycles.Lemmas.SatData.Order14
public import SmallGraphsPowerCycles.Lemmas.SatData.Order15
public import SmallGraphsPowerCycles.Lemmas.SatData.Order16
public section
namespace VerifiedSat

open scoped Classical in
/-- Theorem 2.1 for nonempty graphs through order sixteen. -/
theorem throughSixteen (n : Nat) (hp : 0 < n) (hn : n ≤ 16)
    (G : SimpleGraph (Fin n)) (hd : ∀ v, 3 ≤ G.degree v) :
    (∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 4) ∨
    (∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 8) := by
  by_cases h : n ≤ 10
  · exact VerifiedSat.throughTen n hp h G hd
  have hh : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Order11.forced G hd
  · exact Order12.forced G hd
  · exact Order13.forced G hd
  · exact Order14.forced G hd
  · exact Order15.forced G hd
  · exact Order16.forced G hd

end VerifiedSat
