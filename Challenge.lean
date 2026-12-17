module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation

public section
namespace SmallGraphsPowerCycles

/-- The outer Hamiltonian circuit, with indices modulo 30. -/
@[expose] def outer : List (Fin 30 × Fin 30) :=
  (List.finRange 30).map fun x => (x, x + 1)

/-- The fifteen chords in the labelling of Garcia, Section 4. -/
@[expose] def chords : List (Fin 30 × Fin 30) :=
  (List.finRange 5).flatMap fun t =>
    let k : Fin 30 := 6 * (t.castLE (by decide) : Fin 30)
    [(29+k,12+k),(28+k,7+k),(26+k,3+k)]

/-- The Tutte–Coxeter graph, taking each listed edge in both directions. -/
@[expose] def base : SimpleGraph (Fin 30) :=
  SimpleGraph.fromRel fun x y => (x,y) ∈ outer ++ chords

/-- Section 3. Within each copy of H₇ the order is u,v,w,a,b,c,d.
Copy A uses 0–6, B uses 7–13, and z is 14. The last three edges join them. -/
@[expose] def inside : List (Fin 15 × Fin 15) :=
  [(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4),
   (8,10),(10,11),(11,9),(12,8),(9,13),(10,12),(12,7),(7,13),(13,11),
   (1,8),(2,14),(14,9)]

/-- At each base vertex, the neighbour facing u in Garcia's Appendix A. -/
@[expose] def chosen : Fin 30 → Fin 30 :=
  ![1,0,1,2,3, 4,5,6,7,2, 9,10,11,4,13, 8,15,0,19,20, 19,14,1,6,11, 16,3,20,7,28]

/-- The attachment at x facing its neighbour y. The terminals u,v,w of H₁₅
are z, u_B, u_A respectively. Originally u faces the chord. In the repair
it faces the selected neighbour. Among the remaining two neighbours, assign
v to the first in the order successor, predecessor, chord, and w to the other. -/
@[expose] def port (repair : Bool) (x y : Fin 30) : Fin 15 :=
  if repair then
    if y = chosen x then 14
    else if y = x + 1 ∨ (chosen x = x + 1 ∧ y = x + 29) then 7 else 0
  else if y = x + 1 then 7 else if y = x + 29 then 0 else 14

/-- Each base edge links its assigned terminals in the corresponding copies. -/
@[expose] def links (repair : Bool) :
    List ((Fin 30 × Fin 15) × (Fin 30 × Fin 15)) :=
  (outer ++ chords).map fun e =>
    ((e.1,port repair e.1 e.2),(e.2,port repair e.2 e.1))

/-- Exoo's specified expansion (false) and Garcia's repair (true). -/
@[expose] def expansion (repair : Bool) : SimpleGraph (Fin 30 × Fin 15) :=
  SimpleGraph.fromRel fun x y =>
    (x.1 = y.1 ∧ (x.2,y.2) ∈ inside) ∨ (x,y) ∈ links repair

/-- Existence of a simple cycle of the given edge length. -/
@[expose] def hasCycle {V : Type} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = n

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
  sorry

open scoped Classical in
/-- Theorem 4.2. The specific Appendix A expansion witnesses f(5) ≤ 450. -/
theorem repaired :
    Fintype.card (Fin 30 × Fin 15) = 450 ∧
    (expansion true).IsRegularOfDegree 3 ∧
    ¬ hasCycle (expansion true) 4 ∧ ¬ hasCycle (expansion true) 8 ∧
    ¬ hasCycle (expansion true) 16 ∧ ¬ hasCycle (expansion true) 32 := by
  sorry

end SmallGraphsPowerCycles
