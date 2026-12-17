module
public import SmallGraphsPowerCycles.Lemmas.SatProof
public section
namespace VerifiedSat

open scoped Classical in
/-- A partial instance of Garcia's Theorem 2.1, up through order 10. -/
theorem throughTen (n : Nat) (hp : 0 < n) (hn : n ≤ 10)
    (G : SimpleGraph (Fin n)) (hd : ∀ v, 3 ≤ G.degree v) :
    (∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 4) ∨
    (∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 8) := by
  have hlo : 3 < n := by
    simpa using lt_of_le_of_lt (hd ⟨0,hp⟩) (G.degree_lt_card_verts ⟨0,hp⟩)
  have h : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (Case4.lower G hd)
  · exact .inl (Case5.lower G hd)
  · exact .inl (Case6.lower G hd)
  · exact .inl (Case7.lower G hd)
  · exact .inl (Case8.lower G hd)
  · exact .inl (Case9.lower G hd)
  · exact Case10.lower G hd

end VerifiedSat
