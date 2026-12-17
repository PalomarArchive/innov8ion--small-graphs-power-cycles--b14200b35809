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

/-- The graph is cubic and has no cycle of length 2^m for 0 ≤ m ≤ k.
The vertex type fixes its order. -/
@[expose] def Avoids {U : Type} [Fintype U] (G : SimpleGraph U) (k : ℕ) : Prop :=
  G.IsRegularOfDegree 3 ∧ ∀ m : ℕ, m ≤ k → ¬ hasCycle G (2^m)

/-- Incidences of the edge v–w on a tour, counted at its v end. -/
@[expose] noncomputable def incidences (v w : V) (ts : List (V × V × V)) : ℕ :=
  (ts.map fun t => if t.2.1 = v ∧ (t.1 = w ∨ t.2.2 = w) then 1 else 0).sum

end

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

open scoped Classical

/-- The four-cycle assertion from Table 1 for nonempty graphs. -/
theorem belowTen (n : ℕ) (hp : 0 < n) (hn : n ≤ 9)
    (G : SimpleGraph (Fin n)) (hd : ∀ v, 3 ≤ G.degree v) : hasCycle G 4 := by
  sorry

/-- Theorem 2.1 for nonempty graphs through order sixteen. -/
theorem smallOrders (n : ℕ) (hp : 0 < n) (hn : n ≤ 16)
    (G : SimpleGraph (Fin n)) (hd : ∀ v, 3 ≤ G.degree v) : hasCycle G 4 ∨ hasCycle G 8 := by
  sorry

theorem example24 : ∃ G : SimpleGraph (Fin 24), G.IsRegularOfDegree 3 ∧
    ¬ hasCycle G 4 ∧ ¬ hasCycle G 8 := by
  sorry

theorem example78 : ∃ G : SimpleGraph (Fin 78), G.IsRegularOfDegree 3 ∧
    ¬ hasCycle G 4 ∧ ¬ hasCycle G 8 ∧ ¬ hasCycle G 16 := by
  sorry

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
  sorry

/-- Lemma 3.2 in its cycle-length form, allowing arbitrary internal graphs. -/
theorem cycleWindow {V W : Type} (B : SimpleGraph V) [B.LocallyFinite]
    (H : V → SimpleGraph W) (P : V → V → W) (hB : B.IsRegularOfDegree 3) (n : ℕ) :
    hasCycle (replaceGraph B H P) n ↔ (∃ x, hasCycle (H x) n) ∨ window B H P n := by
  sorry

/-- The interval of lengths over one fixed cycle. The cut edge adds one to m. -/
theorem interval {V : Type} (B : SimpleGraph V) (P : V → V → Fin 15) (hP : Wiring B P)
    {x y : V} (e : B.Adj y x) (q : B.Walk x y) (hc : (q.cons e).IsCycle) (m : ℕ) :
    pathSum (fun _ => fifteen) P q (P x y) (P y x) m ↔
      4 * (q.length + 1) ≤ m + 1 ∧
      6 * (q.length + 1) ≤ m + 1 + 2 * uCount P (turns q y x) ∧
      m + 1 ≤ 15 * (q.length + 1) := by
  sorry

/-- Theorem 5.1 for every supplied base, with existence of a wiring. -/
theorem upperBound {V : Type} [Fintype V] [Nonempty V] (B : SimpleGraph V)
    (hB : B.IsRegularOfDegree 3) (k : ℕ) (hk : 4 ≤ k)
    (hg : ∀ x (p : B.Walk x x), p.IsCycle → 2^(k-2) < p.length) :
    Fintype.card (V × Fin 15) = 15 * Fintype.card V ∧
    (∃ P, Wiring B P) ∧ ∀ P, Wiring B P → Avoids (replaceGraph B (fun _ => fifteen) P) k := by
  sorry

/-- A cubic graph on 30,720 vertices witnessing f(6) ≤ 30,720. -/
theorem boundSix :
    Fintype.card (Fin 2048 × Fin 15) = 30720 ∧
    ∃ G : SimpleGraph (Fin 2048 × Fin 15), Avoids G 6 := by
  sorry

/-- Lemma 5.2 for any finite set of tours and lower bounds on edge counts. -/
theorem obstruction {V : Type} {B : SimpleGraph V} {P : V → V → Fin 15}
    [Fintype V] (hB : B.IsRegularOfDegree 3) (hP : Wiring B P)
    (l : ℕ) (hl : 13 ≤ l) (hl' : l ≤ 16)
    (C : Finset (List (V × V × V))) (ht : ∀ t ∈ C, Tour B l t)
    (c : V → ℕ) (hc : ∀ v w, B.Adj v w → c v ≤ ∑ t ∈ C, incidences v w t)
    (hlarge : (3*l - 33) * C.card < ∑ v, c v) :
    hasCycle (replaceGraph B (fun _ => fifteen) P) 64 := by
  sorry

end SmallGraphsPowerCycles
