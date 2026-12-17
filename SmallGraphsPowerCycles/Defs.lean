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

open SimpleGraph SimpleGraph.Walk

@[expose] def seven : SimpleGraph (Fin 7) :=
  .fromRel fun a b => (a,b) ∈ ([(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)] :
    List (Fin 7 × Fin 7))

@[expose] def fifteen : SimpleGraph (Fin 15) :=
  .fromRel fun a b => (a,b) ∈ inside

@[expose] def hasPathLength {V : Type} (G : SimpleGraph V) (x y : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length = n

section
variable {V W : Type} (B : SimpleGraph V) (H : V → SimpleGraph W) (portAt : V → V → W)

/-- One edge per base edge, joining the specified vertices of the two copies.
Different gadgets may use the same label type by leaving unused labels isolated. -/
@[expose] def replaceGraph : SimpleGraph (V × W) where
  Adj x y := (x.1 = y.1 ∧ (H x.1).Adj x.2 y.2) ∨
    (B.Adj x.1 y.1 ∧ x.2 = portAt x.1 y.1 ∧ y.2 = portAt y.1 x.1)
  symm := by
    constructor
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change (x = y ∧ (H x).Adj a b) ∨ _ at h
    rcases h with ⟨rfl,h⟩ | ⟨h,h1,h2⟩
    · exact .inl ⟨rfl,h.symm⟩
    · exact .inr ⟨h.symm,h2,h1⟩
  loopless := by
    constructor
    rintro x (⟨_,h⟩ | ⟨h,_⟩) <;> exact h.ne rfl

variable {B}

/-- For a base walk, choose one simple internal path at each visited vertex,
including both ends. Add one per base edge and the chosen path lengths. -/
@[expose] def pathSum {x y : V} (q : B.Walk x y) (a b : W) (n : ℕ) : Prop :=
  match q with
  | @nil _ _ u => ∃ r : (H u).Walk a b, r.IsPath ∧ n = r.length
  | @cons _ _ u v _ _ q' =>
    ∃ r : (H u).Walk a (portAt u v), r.IsPath ∧
      ∃ m, pathSum q' (portAt v u) b m ∧ n = r.length + 1 + m

variable (B)

/-- A base cycle is cut at its first edge y–x. The remaining simple path
visits each copy on this cycle once, from the incoming port at x to the outgoing port at y. -/
@[expose] def window (n : ℕ) : Prop :=
  ∃ (x y : V) (h : B.Adj y x) (q : B.Walk x y), (q.cons h).IsCycle ∧
    ∃ m, pathSum H portAt q (portAt x y) (portAt y x) m ∧ n = m + 1

end

/-- The three incident edges at a base vertex use the three distinct terminals. -/
@[expose] def Wiring {V : Type} (B : SimpleGraph V) (P : V → V → Fin 15) : Prop :=
  ∀ x, Set.BijOn (P x) (B.neighborSet x) ({14,7,0} : Set (Fin 15))

section
variable {V : Type} {B : SimpleGraph V}
open scoped Classical

/-- List the incoming neighbour, centre and outgoing neighbour at each visit.
The two arguments after q supply the neighbours outside the open walk. -/
@[expose] def turns {x y : V} (q : B.Walk x y) (a b : V) : List (V × V × V) :=
  match q with
  | @nil _ _ u => [(a,u,b)]
  | @cons _ _ u v _ _ q' => (a,u,v) :: turns q' u b

@[expose] def uCount (P : V → V → Fin 15) (ts : List (V × V × V)) : ℕ :=
  (ts.map fun t => if P t.2.1 t.1 = 14 ∨ P t.2.1 t.2.2 = 14 then 1 else 0).sum

/-- An oriented tour records the two neighbours on each visit of a simple
base cycle. The same cycle may have different choices of starting point. -/
@[expose] def Tour (B : SimpleGraph V) (l : ℕ) (ts : List (V × V × V)) : Prop :=
  ∃ (x y : V) (h : B.Adj y x) (q : B.Walk x y), (q.cons h).IsCycle ∧
    q.length + 1 = l ∧ ts = turns q y x

/-- An explicit cubic graph with no power-of-two cycles through index k.
The vertex type fixes its order. -/
@[expose] def Avoids {U : Type} [Fintype U] (G : SimpleGraph U) (k : ℕ) : Prop :=
  G.IsRegularOfDegree 3 ∧ ∀ m : ℕ, m ≤ k → ¬ hasCycle G (2^m)

/-- Incidences of the edge v–w on a tour, counted at its v end. -/
@[expose] noncomputable def incidences (v w : V) (ts : List (V × V × V)) : ℕ :=
  (ts.map fun t => if t.2.1 = v ∧ (t.1 = w ∨ t.2.2 = w) then 1 else 0).sum

end

end SmallGraphsPowerCycles
