module
public import SmallGraphsPowerCycles.Lemmas.SatCombined
public section
namespace VerifiedSat

open scoped Classical in
/-- The no-4-cycle claim in Garcia's Table 1 caption for nonempty graphs. -/
theorem throughNine (n : Nat) (hp : 0 < n) (hn : n ≤ 9)
    (G : SimpleGraph (Fin n)) (hd : ∀ v, 3 ≤ G.degree v) :
    ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 4 := by
  have hlo : 3 < n := by
    simpa using lt_of_le_of_lt (hd ⟨0,hp⟩) (G.degree_lt_card_verts ⟨0,hp⟩)
  have h : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Case4.lower G hd
  · exact Case5.lower G hd
  · exact Case6.lower G hd
  · exact Case7.lower G hd
  · exact Case8.lower G hd
  · exact Case9.lower G hd

end VerifiedSat
