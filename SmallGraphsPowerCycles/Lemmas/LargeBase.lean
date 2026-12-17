module

public import SmallGraphsPowerCycles.Basic
public import SmallGraphsPowerCycles.Lemmas.CoverData
public import Mathlib.Combinatorics.SimpleGraph.Girth

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

section
variable {V : Type} {G : SimpleGraph V} {x : V}

/-- Along either direction from the root of a cycle, the labels must rise
by one at each of the first eight steps. There is at most one neighbour
of smaller label, namely the preceding vertex. -/
private theorem ascending (d : V → ℕ) (h0 : d x = 0)
    (step : ∀ a b, G.Adj a b → d a < 8 → d b + 1 = d a ∨ d b = d a + 1)
    (unique : ∀ a b c, G.Adj a b → G.Adj a c → d a ≤ 8 →
      d b < d a → d c < d a → b = c)
    (p : G.Walk x x) (hp : p.IsCycle) (i : ℕ) (hi : i ≤ 8) (hl : i ≤ p.length) :
    d (p.getVert i) = i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simpa using h0
    | succ j =>
      have hcurr := ih j (by omega) (by omega) (by omega)
      have hnext := p.adj_getVert_succ (i := j) (by omega)
      rcases step _ _ hnext (by omega) with hdown | hup
      · cases j with
        | zero => omega
        | succ k =>
          have hprev := ih k (by omega) (by omega) (by omega)
          have hback := (p.adj_getVert_succ (i := k) (by omega)).symm
          have he := unique _ _ _ hback hnext (by omega) (by omega) (by omega)
          by_cases hm : k = 0
          · have h3 := (isCycle_iff_isPath_tail_and_le_length.mp hp).2
            have := hp.getVert_injOn' (show k < p.length by omega)
              (show k+1+1 < p.length by omega) he
            omega
          · have := hp.getVert_injOn (show k ∈ Set.Ioc 0 p.length from ⟨by omega, by omega⟩)
              (show k+1+1 ∈ Set.Ioc 0 p.length from ⟨by omega, by omega⟩) he
            omega
      · omega

/-- A cycle through a root with these labels has length at least 17.
For length 16 the two approaches to its midpoint contradict uniqueness. -/
private theorem root_bound (d : V → ℕ) (h0 : d x = 0)
    (step : ∀ a b, G.Adj a b → d a < 8 → d b + 1 = d a ∨ d b = d a + 1)
    (unique : ∀ a b c, G.Adj a b → G.Adj a c → d a ≤ 8 →
      d b < d a → d c < d a → b = c)
    (p : G.Walk x x) (hp : p.IsCycle) : 17 ≤ p.length := by
  by_contra! hs
  have h := ascending d h0 step unique p hp
  have r := ascending d h0 step unique p.reverse hp.reverse
  have h3 := (isCycle_iff_isPath_tail_and_le_length.mp hp).2
  have h8 : 8 ≤ p.length := by
    by_contra! hlt
    have hbad := h p.length (by omega) le_rfl
    rw [getVert_length, h0] at hbad
    omega
  have hmid := h 8 le_rfl h8
  have hrev := r (p.length - 8) (by omega) (by rw [length_reverse]; omega)
  rw [getVert_reverse, show p.length - (p.length - 8) = 8 by omega] at hrev
  have h16 : p.length = 16 := by omega
  have h7 := h 7 (by decide) (by omega)
  have h9 := r 7 (by decide) (by rw [length_reverse]; omega)
  rw [getVert_reverse, show p.length - 7 = 9 by omega] at h9
  have he := unique (p.getVert 8) (p.getVert 7) (p.getVert 9)
    (p.adj_getVert_succ (i := 7) (by omega)).symm
    (p.adj_getVert_succ (i := 8) (by omega)) (by omega) (by omega) (by omega)
  have := hp.getVert_injOn' (show 7 < p.length by omega) (show 9 < p.length by omega) he
  omega

end

namespace Cover

private abbrev Node := Fin 2048

private def back (a b : ℕ) : Bool :=
  Nat.beq (t0 a) b || Nat.beq (t1 a) b || Nat.beq (t2 a) b

/-- Each row lists three distinct, in-range neighbours. There are no loops,
and the neighbour relation is symmetric. -/
private def row (v : ℕ) : Bool :=
  Nat.ble (t0 v) 2047 && Nat.ble (t1 v) 2047 && Nat.ble (t2 v) 2047 &&
  !(back v v) && !(Nat.beq (t0 v) (t1 v)) && !(Nat.beq (t0 v) (t2 v)) &&
  !(Nat.beq (t1 v) (t2 v)) && back (t0 v) v && back (t1 v) v && back (t2 v) v

/-- Proposed endomorphism, with a left inverse on all vertices. -/
private def move (p q : ℕ → ℕ) (v : ℕ) : Bool :=
  Nat.ble (p v) 2047 && Nat.beq (q (p v)) v &&
  Nat.beq (p (t0 v)) (t0 (p v)) && Nat.beq (p (t1 v)) (t1 (p v)) &&
  Nat.beq (p (t2 v)) (t2 (p v))

private def smaller (v : ℕ) : Bool :=
  Nat.ble v 3 || !(Nat.ble v (t3 v)) || !(Nat.ble v (t4 v)) ||
  !(Nat.ble v (t5 v)) || !(Nat.ble v (t6 v))

private def nextLevel (a b : ℕ) : Bool :=
  Nat.beq (Nat.add b 1) a || Nat.beq b (Nat.add a 1)

/-- Below level eight every step changes level by one. Through level
eight, at most one neighbour is on a lower level. -/
private def layer (d : ℕ → ℕ) (v : ℕ) : Bool :=
  let a := d v
  let b := d (t0 v)
  let c := d (t1 v)
  let e := d (t2 v)
  Nat.ble 9 a ||
    ((Nat.ble 8 a || (nextLevel a b && nextLevel a c && nextLevel a e)) &&
      (Nat.ble a b || Nat.ble a c) && (Nat.ble a b || Nat.ble a e) &&
      (Nat.ble a c || Nat.ble a e))

private def check (f : ℕ → Bool) : Bool := (List.range 2048).all f

private theorem use_check {f : ℕ → Bool} (h : check f = true) (x : Node) :
    f x.val = true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr x.isLt)

section
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem vertices : check row = true := by decide +kernel
private theorem smaller_ok : check smaller = true := by decide +kernel
private theorem move3 : check (move t3 t7) = true := by decide +kernel
private theorem move4 : check (move t4 t8) = true := by decide +kernel
private theorem move5 : check (move t5 t9) = true := by decide +kernel
private theorem move6 : check (move t6 t10) = true := by decide +kernel
private theorem level0 : check (layer t11) = true := by decide +kernel
private theorem level1 : check (layer t12) = true := by decide +kernel
private theorem level2 : check (layer t13) = true := by decide +kernel
private theorem level3 : check (layer t14) = true := by decide +kernel

/-- The constant zero labelling fails the step test at the root. -/
private theorem reject_constant : check (layer fun _ => 0) = false := by decide +kernel

end

private def raw (x y : ℕ) : Prop := t0 x = y ∨ t1 x = y ∨ t2 x = y

private theorem not_bool (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> decide

private theorem row_spec (v : Node) :
    t0 v ≤ 2047 ∧ t1 v ≤ 2047 ∧ t2 v ≤ 2047 ∧ ¬ raw v v ∧
    t0 v ≠ t1 v ∧ t0 v ≠ t2 v ∧ t1 v ≠ t2 v ∧
    raw (t0 v) v ∧ raw (t1 v) v ∧ raw (t2 v) v := by
  simpa only [raw, row, back, Bool.and_eq_true, Bool.or_eq_true,
    not_bool, Nat.ble_eq, Nat.beq_eq, and_assoc, or_assoc, ne_eq]
    using use_check vertices v

private def graph : SimpleGraph Node where
  Adj x y := raw x y
  symm := by
    constructor
    intro x y h
    obtain ⟨_,_,_,_,_,_,_,ha,hb,hc⟩ := row_spec x
    rcases h with h|h|h
    · exact h ▸ ha
    · exact h ▸ hb
    · exact h ▸ hc
  loopless := ⟨fun x => (row_spec x).2.2.2.1⟩

open scoped Classical in
private theorem regular : graph.IsRegularOfDegree 3 := by
  intro x
  obtain ⟨ha,hb,hc,_,hab,hac,hbc,_⟩ := row_spec x
  let a : Node := ⟨t0 x, by omega⟩
  let b : Node := ⟨t1 x, by omega⟩
  let c : Node := ⟨t2 x, by omega⟩
  have h : graph.neighborFinset x = {a,b,c} := by
    ext y
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    change (t0 x = y.val ∨ t1 x = y.val ∨ t2 x = y.val) ↔ _
    simp only [Fin.ext_iff, a, b, c, eq_comm]
  have ab : a ≠ b := fun e => hab (congrArg Fin.val e)
  have ac : a ≠ c := fun e => hac (congrArg Fin.val e)
  have bc : b ≠ c := fun e => hbc (congrArg Fin.val e)
  rw [← card_neighborFinset_eq_degree, h]
  simp [ab,ac,bc]

private theorem move_spec {p q : ℕ → ℕ} (h : check (move p q) = true) (x : Node) :
    p x ≤ 2047 ∧ q (p x) = x ∧ p (t0 x) = t0 (p x) ∧
    p (t1 x) = t1 (p x) ∧ p (t2 x) = t2 (p x) := by
  simpa only [move, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] using use_check h x

private def action {p q : ℕ → ℕ} (h : check (move p q) = true) : graph →g graph where
  toFun x := ⟨p x.val, Nat.lt_succ_of_le (move_spec h x).1⟩
  map_rel' := by
    intro x y hxy
    obtain ⟨_,_,h0,h1,h2⟩ := move_spec h x
    change raw (p x) (p y)
    rcases hxy with he|he|he
    · exact .inl (h0.symm.trans (congrArg p he))
    · exact .inr (.inl (h1.symm.trans (congrArg p he)))
    · exact .inr (.inr (h2.symm.trans (congrArg p he)))

private theorem action_injective {p q : ℕ → ℕ} (h : check (move p q) = true) :
    Function.Injective (action h) := by
  intro x y he
  have hv : p x.val = p y.val := congrArg Fin.val he
  apply Fin.ext
  exact (move_spec h x).2.1.symm.trans ((congrArg q hv).trans (move_spec h y).2.1)

private theorem descent (x : Node) : x.val ≤ 3 ∨
    ∃ f : graph →g graph, Function.Injective f ∧ (f x).val < x.val := by
  have h := use_check smaller_ok x
  simp only [smaller, Bool.or_eq_true, not_bool, Nat.ble_eq, not_le, or_assoc] at h
  rcases h with h|h|h|h|h
  · exact .inl h
  · exact .inr ⟨action move3, action_injective move3, h⟩
  · exact .inr ⟨action move4, action_injective move4, h⟩
  · exact .inr ⟨action move5, action_injective move5, h⟩
  · exact .inr ⟨action move6, action_injective move6, h⟩

private theorem layer_spec {d : ℕ → ℕ} (h : check (layer d) = true) (x : Node) :
    9 ≤ d x ∨
    (8 ≤ d x ∨
      (d (t0 x) + 1 = d x ∨ d (t0 x) = d x + 1) ∧
      (d (t1 x) + 1 = d x ∨ d (t1 x) = d x + 1) ∧
      (d (t2 x) + 1 = d x ∨ d (t2 x) = d x + 1)) ∧
    (d x ≤ d (t0 x) ∨ d x ≤ d (t1 x)) ∧
    (d x ≤ d (t0 x) ∨ d x ≤ d (t2 x)) ∧
    (d x ≤ d (t1 x) ∨ d x ≤ d (t2 x)) := by
  simpa only [layer, nextLevel, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
    and_assoc] using use_check h x

private theorem step_of_layer {d : ℕ → ℕ} (h : check (layer d) = true)
    (x y : Node) (hxy : graph.Adj x y) (hx : d x < 8) :
    d y + 1 = d x ∨ d y = d x + 1 := by
  obtain ⟨h0,h1,h2⟩ := ((layer_spec h x).resolve_left (by omega)).1.resolve_left (by omega)
  rcases hxy with e|e|e
  · rwa [← e]
  · rwa [← e]
  · rwa [← e]

private theorem unique_of_layer {d : ℕ → ℕ} (h : check (layer d) = true)
    (x y z : Node) (hxy : graph.Adj x y) (hxz : graph.Adj x z) (hx : d x ≤ 8)
    (hy : d y < d x) (hz : d z < d x) : y = z := by
  obtain ⟨h01,h02,h12⟩ := ((layer_spec h x).resolve_left (by omega)).2
  apply Fin.ext
  rcases hxy with e|e|e <;> rcases hxz with f|f|f <;>
    rw [← e] at hy ⊢ <;> rw [← f] at hz ⊢ <;> omega

private theorem first_four (x : Node) (hx : x.val ≤ 3) (p : graph.Walk x x)
    (hp : p.IsCycle) : 17 ≤ p.length := by
  have h : ∃ d : ℕ → ℕ, d x.val = 0 ∧ check (layer d) = true := by
    obtain ⟨n,hn⟩ := x
    change n ≤ 3 at hx
    have cases_n : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases cases_n with rfl|rfl|rfl|rfl
    · exact ⟨t11, (show t11 0 = 0 by decide +kernel), level0⟩
    · exact ⟨t12, (show t12 1 = 0 by decide +kernel), level1⟩
    · exact ⟨t13, (show t13 2 = 0 by decide +kernel), level2⟩
    · exact ⟨t14, (show t14 3 = 0 by decide +kernel), level3⟩
  obtain ⟨d,hd,hc⟩ := h
  exact root_bound (fun v : Node => d v.val) hd (step_of_layer hc) (unique_of_layer hc) p hp

/-- Repeatedly map a cycle to one of the four roots. Each step strictly
decreases the numerical index and preserves both simplicity and length. -/
private theorem bound (x : Node) (p : graph.Walk x x) (hp : p.IsCycle) :
    17 ≤ p.length := by
  induction x using WellFounded.induction (measure (fun v : Node => v.val)).wf with
  | h x ih =>
    rcases descent x with hx|⟨f,hf,hx⟩
    · exact first_four x hx p hp
    · have h := ih (f x) hx (p.map f) (hp.map hf)
      rwa [length_map] at h

end Cover

open scoped Classical in
theorem largeBase : ∃ B : SimpleGraph (Fin 2048), B.IsRegularOfDegree 3 ∧
    ∀ v (p : B.Walk v v), p.IsCycle → 17 ≤ p.length := by
  exact ⟨Cover.graph, Cover.regular, Cover.bound⟩

end SmallGraphsPowerCycles
