module

public import SmallGraphsPowerCycles.Lemmas.Wiring
public import SmallGraphsPowerCycles.Lemmas.LargeBase

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk
open scoped Classical

variable {V : Type} {B : SimpleGraph V} {P : V → V → Fin 15}

private theorem reversePath {a b : Fin 15} {n : ℕ} :
    hasPathLength fifteen a b n ↔ hasPathLength fifteen b a n := by
  constructor <;> rintro ⟨p,hp,rfl⟩ <;> exact ⟨p.reverse,hp.reverse,length_reverse p⟩

/-- A visit through u uses at least three edges, a v–w visit at least five. -/
private theorem visitInterval {x a b : V} (hP : Wiring B P)
    (ha : B.Adj x a) (hb : B.Adj x b) (h : a ≠ b) (n : ℕ) :
    hasPathLength fifteen (P x a) (P x b) n ↔
      5 ≤ n + 2 * (if P x a = 14 ∨ P x b = 14 then 1 else 0) ∧ n ≤ 14 := by
  have hne : P x a ≠ P x b := fun e => h ((hP x).injOn ha hb e)
  have h₁ := (hP x).mapsTo (show a ∈ B.neighborSet x from ha)
  have h₂ := (hP x).mapsTo (show b ∈ B.neighborSet x from hb)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  obtain ⟨_,_,_,_,_,huv,huw,hvw⟩ := gadgetSpectra n
  have hvu := reversePath.trans huv
  have hwu := reversePath.trans huw
  have hwv := reversePath.trans hvw
  rcases h₁ with e|e|e <;> rcases h₂ with f|f|f <;>
    simp [e, f, huv, huw, hvw, hvu, hwu, hwv] at hne ⊢

/-- List the incoming neighbour, centre and outgoing neighbour at each visit.
The two arguments after q supply the neighbours outside the open walk. -/
@[expose] def turns {x y : V} (q : B.Walk x y) (a b : V) : List (V × V × V) :=
  match q with
  | @nil _ _ u => [(a,u,b)]
  | @cons _ _ u v _ _ q' => (a,u,v) :: turns q' u b

@[expose] def uCount (P : V → V → Fin 15) (ts : List (V × V × V)) : ℕ :=
  (ts.map fun t => if P t.2.1 t.1 = 14 ∨ P t.2.1 t.2.2 = 14 then 1 else 0).sum

private theorem uCountLe {x y : V} (q : B.Walk x y) (a b : V) :
    uCount P (turns q a b) ≤ q.length + 1 := by
  induction q generalizing a with
  | nil => simp [turns, uCount]; split <;> simp
  | @cons x y z he q ih =>
    specialize ih x
    simp only [turns, length_cons, uCount, List.map_cons, List.sum_cons] at *
    split <;> omega

private theorem pathInterval (hP : Wiring B P) {x y : V} (q : B.Walk x y)
    (hq : q.IsPath) {a b : V} (ha : B.Adj x a) (hb : B.Adj y b)
    (hl : s(x,a) ∉ q.edges) (hr : s(y,b) ∉ q.edges)
    (hne : x = y → a ≠ b) (n : ℕ) :
    pathSum (fun _ => fifteen) P q (P x a) (P y b) n ↔
      4 * (q.length + 1) ≤ n + 1 ∧ 6 * (q.length + 1) ≤ n + 1 + 2 * uCount P (turns q a b) ∧
      n + 1 ≤ 15 * (q.length + 1) := by
  induction q generalizing a n with
  | @nil x =>
    rw [pathSum, turns]
    simp only [uCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, length_nil,
      Nat.add_zero]
    rw [show (∃ r : fifteen.Walk (P x a) (P x b), r.IsPath ∧ n = r.length) ↔
          hasPathLength fifteen (P x a) (P x b) n by simp [hasPathLength, eq_comm]]
    rw [visitInterval hP ha hb (hne rfl)]
    split <;> omega
  | @cons x y z hxy q ih =>
    rw [cons_isPath_iff] at hq
    rw [edges_cons] at hl hr
    have hn : a ≠ y := by rintro rfl; exact hl (by simp)
    have hl' : s(y,x) ∉ q.edges := fun e => hq.2 (q.snd_mem_support_of_mem_edges e)
    have hr' : s(z,b) ∉ q.edges := fun e => hr (List.mem_cons_of_mem _ e)
    have hz : y = z → x ≠ b := by
      rintro rfl rfl
      exact hr (by simp [Sym2.eq_swap])
    specialize ih hq.1 hxy.symm hb hl' hr' hz
    rw [pathSum, turns, length_cons]
    have hc : ∀ t ts, uCount P (t :: ts) =
        (if P t.2.1 t.1 = 14 ∨ P t.2.1 t.2.2 = 14 then 1 else 0) + uCount P ts := by
      intros; simp [uCount]
    rw [hc]
    dsimp only
    constructor
    · rintro ⟨r,hp,m,hm,hnm⟩
      have h1 := (visitInterval hP ha hxy hn _).mp ⟨r,hp,rfl⟩
      have h2 := (ih m).mp hm
      split_ifs at * <;> omega
    · rintro ⟨hlow,hmin,hmax⟩
      have bound := uCountLe (P := P) q x b
      let d := n - 15 * (q.length + 1)
      let s := max d (if P x a = 14 ∨ P x y = 14 then 3 else 5)
      have hs : hasPathLength fifteen (P x a) (P x y) s := by
        rw [visitInterval hP ha hxy hn]
        unfold s d
        split_ifs <;> omega
      obtain ⟨r,hp,hlen⟩ := hs
      refine ⟨r,hp,n-s-1,(ih _).mpr ?_,?_⟩ <;>
        unfold s d at * <;> split_ifs at * <;> omega


/-- An oriented tour records the two neighbours on each visit of a simple
base cycle. The same cycle may have different choices of starting point. -/
@[expose] def Tour (B : SimpleGraph V) (l : ℕ) (ts : List (V × V × V)) : Prop :=
  ∃ (x y : V) (h : B.Adj y x) (q : B.Walk x y), (q.cons h).IsCycle ∧
    q.length + 1 = l ∧ ts = turns q y x

theorem exactWindow (hP : Wiring B P) (n : ℕ) :
    window B (fun _ => fifteen) P n ↔
      ∃ l ts, Tour B l ts ∧ 4*l ≤ n ∧ 6*l ≤ n + 2*uCount P ts ∧ n ≤ 15*l := by
  have h {x y : V} (e : B.Adj y x) (q : B.Walk x y) (hc : (q.cons e).IsCycle) :=
    pathInterval hP q ((cons_isCycle_iff _ _).mp hc).1 e.symm e
      (by rw [Sym2.eq_swap]; exact ((cons_isCycle_iff _ _).mp hc).2)
      ((cons_isCycle_iff _ _).mp hc).2 (fun eq => (e.ne eq.symm).elim)
  constructor
  · rintro ⟨x,y,e,q,hc,m,hm,rfl⟩
    exact ⟨_,_,⟨x,y,e,q,hc,rfl,rfl⟩, (h e q hc m).mp hm⟩
  · rintro ⟨_,_,⟨x,y,e,q,hc,rfl,rfl⟩,h1,h2,h3⟩
    refine ⟨x,y,e,q,hc,n-1,(h e q hc _).mpr ?_,?_⟩ <;> omega

/-- An explicit cubic graph with no power-of-two cycles through index k.
The vertex type fixes its order. -/
@[expose] def Avoids {U : Type} [Fintype U] (G : SimpleGraph U) (k : ℕ) : Prop :=
  G.IsRegularOfDegree 3 ∧ ∀ m : ℕ, m ≤ k → ¬ hasCycle G (2^m)

private theorem insideSafe (m : ℕ) : ¬ hasCycle fifteen (2^m) := by
  rw [(gadgetSpectra _).2.1]
  by_cases h : m < 4
  · have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> decide
  · have : 16 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ m by omega)
    omega

/-- Theorem 5.1 in construction form, for any supplied cubic base and any wiring. -/
theorem expansionBound [Fintype V] (hB : B.IsRegularOfDegree 3)
    (hP : Wiring B P) {k : ℕ} (hk : 4 ≤ k)
    (hg : ∀ x (p : B.Walk x x), p.IsCycle → 2^(k-2) < p.length) :
    Avoids (replaceGraph B (fun _ => fifteen) P) k := by
  refine ⟨wireCubic B P hP, ?_⟩
  intro m hm hc
  rcases (windowLemma B _ P hB _).mp hc with ⟨_,hi⟩|hw
  · exact insideSafe m hi
  obtain ⟨_,_,⟨x,y,e,q,hq,rfl,rfl⟩,hl,_⟩ := (exactWindow hP _).mp hw
  have hlen := hg y _ hq
  rw [length_cons] at hlen
  have he : 2^k = 2^(k-2) * 4 := by
    calc
      _ = 2^(k-2+2) := by rw [Nat.sub_add_cancel (show 2 ≤ k by omega)]
      _ = _ := by rw [pow_add]; rfl
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hm
  omega

theorem order30720 :
    Fintype.card (Fin 2048 × Fin 15) = 30720 ∧
    ∃ G : SimpleGraph (Fin 2048 × Fin 15), Avoids G 6 := by
  obtain ⟨B,hB,hg⟩ := largeBase
  obtain ⟨P,hP⟩ := existsWiring B hB
  exact ⟨by simp, _, expansionBound hB hP (by decide : 4 ≤ 6) hg⟩


/-- Incidences of the edge v–w on a tour, counted at its v end. -/
@[expose] noncomputable def incidences (v w : V) (ts : List (V × V × V)) : ℕ :=
  (ts.map fun t => if t.2.1 = v ∧ (t.1 = w ∨ t.2.2 = w) then 1 else 0).sum

private theorem uCount_eq [Fintype V] (hP : Wiring B P) (pick : V → V)
    (hp : ∀ x, B.Adj x (pick x)) (hu : ∀ x, P x (pick x) = 14)
    {x y : V} (q : B.Walk x y) (a b : V) (ha : B.Adj x a) (hb : B.Adj y b) :
    uCount P (turns q a b) = ∑ v, incidences v (pick v) (turns q a b) := by
  have step (i j k : V) (hi : B.Adj j i) (hk : B.Adj j k) (ts : List (V × V × V)) :
      uCount P ts = ∑ v, incidences v (pick v) ts →
      uCount P ((i,j,k) :: ts) = ∑ v, incidences v (pick v) ((i,j,k) :: ts) := by
    have eq (z : V) (h : B.Adj j z) : P j z = 14 ↔ z = pick j :=
      ⟨fun he => (hP j).injOn h (hp j) (he.trans (hu j).symm), fun e => e.symm ▸ hu j⟩
    simp only [uCount, incidences, List.map_cons, List.sum_cons, eq i hi, eq k hk,
      Finset.sum_add_distrib]
    intro h
    rw [h, Nat.add_right_cancel_iff, Finset.sum_eq_single j]
    · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  induction q generalizing a with
  | @nil x =>
    rw [turns]
    apply step a x b ha hb
    simp [incidences, uCount]
  | @cons x y z he q ih =>
    rw [turns]
    exact step a x y ha he _ (ih x he.symm hb)


/-- Counting obstruction, in the stronger form allowing any finite family of
tours and any valid lower bound on the minimum edge count at each vertex. -/
theorem countingObstruction [Fintype V] (hB : B.IsRegularOfDegree 3) (hP : Wiring B P)
    (l : ℕ) (hl : 13 ≤ l) (hl' : l ≤ 16)
    (C : Finset (List (V × V × V))) (ht : ∀ t ∈ C, Tour B l t)
    (c : V → ℕ) (hc : ∀ v w, B.Adj v w → c v ≤ ∑ t ∈ C, incidences v w t)
    (hlarge : (3*l - 33) * C.card < ∑ v, c v) :
    hasCycle (replaceGraph B (fun _ => fifteen) P) 64 := by
  have hs (x : V) : ∃ y, B.Adj x y ∧ P x y = 14 :=
    (hP x).surjOn (show (14 : Fin 15) ∈ ({14,7,0} : Set (Fin 15)) by simp)
  choose pick hp hu using hs
  by_contra hn
  apply (not_le.mpr hlarge)
  calc
    _ ≤ ∑ v, ∑ t ∈ C, incidences v (pick v) t :=
      Finset.sum_le_sum (fun v _ => hc v (pick v) (hp v))
    _ = ∑ t ∈ C, ∑ v, incidences v (pick v) t := Finset.sum_comm
    _ ≤ ∑ _t ∈ C, (3*l-33) := by
      apply Finset.sum_le_sum
      intro t hm
      have hu' : uCount P t = ∑ v, incidences v (pick v) t := by
        obtain ⟨x,y,h,q,_,_,rfl⟩ := ht t hm
        exact uCount_eq hP pick hp hu q y x h.symm h
      rw [← hu']
      by_contra! hb
      apply hn
      apply (windowLemma B _ P hB 64).mpr
      exact .inr ((exactWindow hP 64).mpr ⟨l,t,ht t hm,by omega,by omega,by omega⟩)
    _ = _ := by simp [Nat.mul_comm]

end SmallGraphsPowerCycles
