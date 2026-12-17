module
public import SmallGraphsPowerCycles.Lemmas.SatRup
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace TinyRup
open SimpleGraph SimpleGraph.Walk
variable {n : Nat} [NeZero n]

def idx (x y : Fin n) := 2 * Nat.pair (min x.val y.val) (max x.val y.val)

def readV (n : Nat) [NeZero n] (i : Nat) : Fin n := ⟨i%n,Nat.mod_lt _ (NeZero.pos n)⟩

open scoped Classical in
noncomputable def bits (G : SimpleGraph (Fin n)) (s : Equiv.Perm (Fin n)) (i : Nat) : Bool :=
  let (x,y) := (i/2).unpair
  decide (G.Adj (s (readV n x)) (s (readV n y))) != decide (i%2=1)

theorem bits_consistent (G : SimpleGraph (Fin n)) (s : Equiv.Perm (Fin n)) :
    Consistent (bits G s) := by
  intro i hi
  have hdiv : (i ^^^ 1) / 2 = i / 2 := by rw [Nat.xor_div_two, show (1:Nat)/2=0 by decide, Nat.xor_zero]
  unfold bits at hi ⊢
  rw [hdiv]
  simp only [Nat.xor_mod_two_eq_one, show (1:Nat)%2=1 by decide, iff_true, decide_not] at hi ⊢
  exact (show ∀ b c : Bool, (b != c) = true → (b != !c) = false by decide) _ _ hi

theorem read_val (v : Fin n) : readV n v.val = v := by
  simp [readV, Nat.mod_eq_of_lt v.isLt]

theorem bits_pos {G : SimpleGraph (Fin n)} {s : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : G.Adj (s x) (s y)) : bits G s (idx x y) = true := by
  rcases le_total x.val y.val with hxy|hyx
  · simp [bits, idx, min_eq_left hxy, max_eq_right hxy, read_val, h]
  · simp [bits, idx, min_eq_right hyx, max_eq_left hyx, read_val, h.symm]

theorem bits_neg {G : SimpleGraph (Fin n)} {s : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : ¬G.Adj (s x) (s y)) : bits G s (idx x y + 1) = true := by
  have hs : ¬G.Adj (s y) (s x) := fun h' => h h'.symm
  have eq (i : Nat) : (2*i+1)/2=i := by omega
  have mod (i : Nat) : (2*i+1)%2=1 := by omega
  rcases le_total x.val y.val with hxy|hyx
  · simp [bits, idx, min_eq_left hxy, max_eq_right hxy, read_val, h, eq, mod]
  · simp [bits, idx, min_eq_right hyx, max_eq_left hyx, read_val, hs, eq, mod]

def Anchored (G : SimpleGraph (Fin n)) (s : Equiv.Perm (Fin n)) : Prop :=
  ∀ v : Fin n, 0 < v.val → v.val < 4 → G.Adj (s 0) (s v)

open scoped Classical in
theorem anchor (G : SimpleGraph (Fin n)) (hn : 4 ≤ n) (hd : ∀ v, 3 ≤ G.degree v) :
    ∃ s, Anchored G s := by
  have h : 2 < (G.neighborFinset 0).card := by rw [card_neighborFinset_eq_degree]; exact hd 0
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  simp only [mem_neighborFinset] at ha hb hc
  have h0a := ha.ne
  have h0b := hb.ne
  have h0c := hc.ne
  let p : Fin 4 → Fin n := ![0,a,b,c]
  have hp : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> grind
  obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hn) p (Fin.castLE_injective hn) hp
  refine ⟨s, ?_⟩
  intro v hv hv'
  have he : v = Fin.castLE hn (⟨v.val,hv'⟩ : Fin 4) := rfl
  have hz : (0 : Fin n) = Fin.castLE hn (0 : Fin 4) := rfl
  have hm : (⟨v.val,hv'⟩ : Fin 4) = 1 ∨ (⟨v.val,hv'⟩ : Fin 4) = 2 ∨ (⟨v.val,hv'⟩ : Fin 4) = 3 := by
    exact (show ∀ x : Fin 4, x.val > 0 → x = 1 ∨ x = 2 ∨ x = 3 by decide) ⟨v.val,hv'⟩ hv
  rw [hz, he, hs, hs]
  rcases hm with e|e|e
  · rw [e]; exact ha
  · rw [e]; exact hb
  · rw [e]; exact hc

def C4 (G : SimpleGraph (Fin n)) := ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 4

omit [NeZero n] in
theorem cycle4 {G : SimpleGraph (Fin n)} {x y z w : Fin n}
    (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z w) (d : G.Adj w x)
    (hx : x ≠ z) (hy : y ≠ w) : C4 G := by
  refine ⟨x, .cons a (.cons b (.cons c (.cons d .nil))), ?_, rfl⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  exact ⟨by simp [isPath_def, hy, hx.symm, a.ne.symm, b.ne, c.ne, d.ne], by simp⟩

/-- Each base clause need only contain the listed literals, so extra bits cannot help refute it. -/
def valid (n : Nat) [NeZero n] (s c : Nat) : Bool :=
  let x := readV n (s % 32)
  let y := readV n (s / 32 % 32)
  let z := readV n (s / 1024 % 32)
  let w := readV n (s / 32768 % 32)
  if s / 1048576 = 0 then
    decide (0 < x.val ∧ x.val < 4) && c.testBit (idx (0 : Fin n) x)
  else if s / 1048576 = 1 then
    (List.finRange n).all fun v =>
      decide (v = x ∨ v = y ∨ v = z) || c.testBit (idx x v)
  else
    decide (x ≠ z ∧ y ≠ w) &&
      c.testBit (idx x y + 1) && c.testBit (idx y z + 1) &&
      c.testBit (idx z w + 1) && c.testBit (idx w x + 1)

open scoped Classical in
theorem valid_sound {G : SimpleGraph (Fin n)} (hd : ∀ v, 3 ≤ G.degree v)
    (hn : ¬ C4 G) {p : Equiv.Perm (Fin n)} (hp : Anchored G p) {s c : Nat}
    (h : valid n s c = true) : Sat (bits G p) c := by
  unfold valid at h
  let x := readV n (s % 32)
  let y := readV n (s / 32 % 32)
  let z := readV n (s / 1024 % 32)
  let w := readV n (s / 32768 % 32)
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_,h.2,bits_pos (hp x h.1.1 h.1.2)⟩
  split at h
  · have hc : ({p y, p z} : Finset _).card < (G.neighborFinset (p x)).card := by
      rw [card_neighborFinset_eq_degree]
      exact lt_of_le_of_lt Finset.card_le_two (hd _)
    obtain ⟨r,hr,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    obtain ⟨v,rfl⟩ := p.surjective r
    replace hr := (G.mem_neighborFinset _ _).mp hr
    obtain H | H := Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp h v (List.mem_finRange _))
    · rcases of_decide_eq_true H with h'|h'|h'
      · exact (hr.ne (congrArg p h'.symm)).elim
      · exact (hne (Finset.mem_insert.mpr (.inl (congrArg p h')))).elim
      · exact (hne (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (congrArg p h'))))).elim
    · exact ⟨_,H,bits_pos hr⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases a : G.Adj (p x) (p y)
    · by_cases b : G.Adj (p y) (p z)
      · by_cases e : G.Adj (p z) (p w)
        · by_cases f : G.Adj (p w) (p x)
          · exact (hn (cycle4 a b e f (p.injective.ne h.1.1.1.1.1) (p.injective.ne h.1.1.1.1.2))).elim
          · exact ⟨_, h.2, bits_neg f⟩
        · exact ⟨_, h.1.2, bits_neg e⟩
      · exact ⟨_, h.1.1.2, bits_neg b⟩
    · exact ⟨_, h.1.1.1.2, bits_neg a⟩

def grounded (n : Nat) [NeZero n] (base : Nat) (src db : Nat → Nat) : Bool :=
  (List.range base).all fun j => valid n (src j) (db j)

open scoped Classical in
theorem forced (hn : 4 ≤ n) {base : Nat} {src db : Nat → Nat}
    (hg : grounded n base src db) (hu : Refuted db base)
    (G : SimpleGraph (Fin n)) (hd : ∀ v, 3 ≤ G.degree v) : C4 G := by
  obtain ⟨p,hp⟩ := anchor G hn hd
  by_contra h
  apply hu (bits G p) (bits_consistent G p)
  intro i hi
  exact valid_sound hd h hp (List.all_eq_true.mp hg _ (List.mem_range.mpr hi))

open scoped Classical in
theorem anchorFive (G : SimpleGraph (Fin 10)) (hd : ∀ v, 3 ≤ G.degree v) (h4 : ¬C4 G) :
    ∃ s : Equiv.Perm (Fin 10), Anchored G s ∧ G.Adj (s 1) (s 4) := by
  have h : 2 < (G.neighborFinset 0).card := by rw [card_neighborFinset_eq_degree]; exact hd 0
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  simp only [mem_neighborFinset] at ha hb hc
  have h0a := ha.ne
  have h0b := hb.ne
  have h0c := hc.ne
  have fresh (x : Fin 10) : ∃ d, G.Adj a d ∧ 0 ≠ d ∧ x ≠ d := by
    have hl : ({0,x} : Finset _).card < (G.neighborFinset a).card := by
      rw [card_neighborFinset_eq_degree]
      exact lt_of_le_of_lt Finset.card_le_two (hd a)
    obtain ⟨d,e,f⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at f
    exact ⟨d,(G.mem_neighborFinset _ _).mp e, Ne.symm f.1, Ne.symm f.2⟩
  obtain ⟨d,had,h0d,hbd,hcd⟩ : ∃ d, G.Adj a d ∧ 0 ≠ d ∧ b ≠ d ∧ c ≠ d := by
    by_cases h : G.Adj a b
    · obtain ⟨d,had,h0d,hbd⟩ := fresh b
      exact ⟨d,had,h0d,hbd, fun he => h4 (cycle4 hb h.symm (he.symm ▸ had) hc.symm h0a hbc)⟩
    · obtain ⟨d,had,h0d,hcd⟩ := fresh c
      exact ⟨d,had,h0d,fun he => h (he.symm ▸ had),hcd⟩
  have had' := had.ne
  let f : Fin 5 → Fin 10 := ![0,1,2,3,4]
  let p : Fin 5 → Fin 10 := ![0,a,b,c,d]
  have hp : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> grind
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  obtain ⟨s,hs⟩ := Equiv.Perm.exists_extending_pair f p hf hp
  have e0 : s 0 = 0 := hs 0
  have e1 : s 1 = a := hs 1
  have e2 : s 2 = b := hs 2
  have e3 : s 3 = c := hs 3
  have e4 : s 4 = d := hs 4
  refine ⟨s, ?_, by rwa [e1,e4]⟩
  intro v hv hv'
  have hm := (show ∀ x : Fin 10, 0 < x.val → x.val < 4 → x = 1 ∨ x = 2 ∨ x = 3 by decide) v hv hv'
  rcases hm with rfl|rfl|rfl
  · rwa [e0,e1]
  · rwa [e0,e2]
  · rwa [e0,e3]

abbrev V := Fin 10
def C8 (G : SimpleGraph V) := ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 8

def eight (x y z w r t u v : V) (c : Nat) : Bool :=
  decide ([y,z,w,r,t,u,v,x].Nodup) &&
    c.testBit (idx x y + 1) && c.testBit (idx y z + 1) &&
    c.testBit (idx z w + 1) && c.testBit (idx w r + 1) &&
    c.testBit (idx r t + 1) && c.testBit (idx t u + 1) &&
    c.testBit (idx u v + 1) && c.testBit (idx v x + 1)

theorem eight_sound {G : SimpleGraph V} (hn : ¬C8 G) (p : Equiv.Perm V)
    (x y z w r t u v : V) (c : Nat) (ok : eight x y z w r t u v c) : Sat (bits G p) c := by
  simp only [eight, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩
  by_contra h
  have edge {i j} (hb : c.testBit (idx i j + 1) = true) : G.Adj (p i) (p j) :=
    Classical.byContradiction (fun he => h ⟨_,hb,bits_neg he⟩)
  apply hn
  refine ⟨p x, .cons (edge h1) (.cons (edge h2) (.cons (edge h3) (.cons (edge h4)
    (.cons (edge h5) (.cons (edge h6) (.cons (edge h7) (.cons (edge h8) .nil))))))), ?_, rfl⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by simp⟩
  rw [isPath_def]
  exact h0.map p.injective

def validTen (s c : Nat) : Bool :=
  if s < 3145728 then valid 10 s c else
  if s = 3145728 then c.testBit (idx (1 : V) 4) else
    eight (readV 10 (s % 16)) (readV 10 (s / 16 % 16))
      (readV 10 (s / 256 % 16)) (readV 10 (s / 4096 % 16))
      (readV 10 (s / 65536 % 16)) (readV 10 (s / 1048576 % 16))
      (readV 10 (s / 16777216 % 16)) (readV 10 (s / 268435456 % 16)) c

def groundedTen (base : Nat) (src db : Nat → Nat) : Bool :=
  (List.range base).all fun j => validTen (src j) (db j)

open scoped Classical in
theorem forcedTen {base : Nat} {src db : Nat → Nat}
    (hg : groundedTen base src db) (hu : Refuted db base)
    (G : SimpleGraph V) (hd : ∀ v, 3 ≤ G.degree v) : C4 G ∨ C8 G := by
  by_cases h4 : C4 G
  · exact .inl h4
  right
  by_contra h8
  obtain ⟨p,hp,he⟩ := anchorFive G hd h4
  apply hu (bits G p) (bits_consistent G p)
  intro i hi
  have h := List.all_eq_true.mp hg _ (List.mem_range.mpr hi)
  dsimp only [validTen] at h
  split at h
  · exact valid_sound hd h4 hp h
  split at h
  · exact ⟨_,h,bits_pos he⟩
  exact eight_sound h8 p _ _ _ _ _ _ _ _ _ h

end TinyRup
