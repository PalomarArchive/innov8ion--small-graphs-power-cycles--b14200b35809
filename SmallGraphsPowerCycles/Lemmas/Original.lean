module

public import SmallGraphsPowerCycles.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

section
local instance : DecidableRel base.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ((x,y) ∈ outer ++ chords ∨ (y,x) ∈ outer ++ chords)))

set_option synthInstance.maxSize 2048 in
local instance (b : Bool) : DecidableRel (expansion b).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧
    (((x.1 = y.1 ∧ (x.2,y.2) ∈ inside) ∨ (x,y) ∈ links b) ∨
      ((y.1 = x.1 ∧ (y.2,x.2) ∈ inside) ∨ (y,x) ∈ links b))))

private theorem fromVertices {V : Type} {G : SimpleGraph V} (l : List V)
    (hn : l ≠ []) (hc : l.IsChain G.Adj)
    (he : l.getLast hn = l.head hn) (hd : l.tail.Nodup) (hl : 4 ≤ l.length) :
    ∃ p : G.Walk (l.head hn) (l.head hn),
      p.IsCycle ∧ p.length = l.length - 1 ∧ p.support = l := by
  let p := (ofSupport l hn hc).copy rfl he
  have pl : p.length = l.length - 1 := by simp [p]
  refine ⟨p, isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, pl, by simp [p]⟩
  rw [isPath_def, support_tail_of_not_nil p (not_nil_iff_lt_length.mpr (by omega))]
  simpa [p] using hd

private theorem eight :
    ∃ p : base.Walk 0 0, p.IsCycle ∧ p.length = 8 ∧
      p.support = [0,17,18,5,6,23,22,1,0] :=
  fromVertices (G := base) [0,17,18,5,6,23,22,1,0] (by decide) (by decide +kernel)
    rfl (by decide) (by decide)

/-- Each row of four vertices traverses one copy of H₁₅. -/
private def tour : List (Fin 30 × Fin 15) :=
  [(0,7),(0,13),(0,9),(0,14),
   (17,14),(17,9),(17,13),(17,7),
   (18,0),(18,6),(18,2),(18,14),
   (5,14),(5,9),(5,13),(5,7),
   (6,0),(6,6),(6,2),(6,14),
   (23,14),(23,2),(23,6),(23,0),
   (22,7),(22,13),(22,9),(22,14),
   (1,14),(1,2),(1,6),(1,0),(0,7)]

private theorem thirtyTwo : hasCycle (expansion false) 32 := by
  obtain ⟨p,hp,hl,_⟩ := fromVertices (G := expansion false) tour (by decide)
    (by decide +kernel) rfl (by decide +kernel) (by decide)
  exact ⟨_,p,hp,hl⟩
end

/-- Proposition 4.1. The displayed base cycle alternates between the listed
chords and outer edges. The original expansion contains a 32-cycle. -/
theorem originalWitness :
    (∃ p : base.Walk 0 0, p.IsCycle ∧ p.length = 8 ∧
      p.support = [0,17,18,5,6,23,22,1,0]) ∧
    (17,0) ∈ chords ∧ (17,18) ∈ outer ∧
    (5,18) ∈ chords ∧ (5,6) ∈ outer ∧
    (23,6) ∈ chords ∧ (22,23) ∈ outer ∧
    (22,1) ∈ chords ∧ (0,1) ∈ outer ∧
    hasCycle (expansion false) 32 := by
  exact ⟨eight, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, thirtyTwo⟩

end SmallGraphsPowerCycles
