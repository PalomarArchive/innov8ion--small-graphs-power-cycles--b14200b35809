module
public import SmallGraphsPowerCycles.Lemmas.SatLex
@[expose] public section
namespace TinyRup.Ordered
open SimpleGraph SimpleGraph.Walk
variable {n : Nat} [NeZero n]

/-- Number graph variables densely while retaining a checked decoding. -/
structure Encoder where
  enc : ℕ → ℕ
  inv : ℕ → ℕ
  left : ∀ i, inv (enc i) = i

variable (E : Encoder)
def idx (x y : Fin n) := 2 * E.enc (Nat.pair (min x.val y.val) (max x.val y.val))

def readV (n : Nat) [NeZero n] (i : Nat) : Fin n := ⟨i%n,Nat.mod_lt _ (NeZero.pos n)⟩


/-- The auxiliary variable records a 1 followed by a 0 in consecutive rows. -/
def aux (x v : Fin n) := 2 * E.enc (Nat.pair (n+x.val) v.val)

open scoped Classical in
noncomputable def value (G : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) (x y : Nat) : Bool :=
  if x < n then decide (G.Adj (p (readV n x)) (p (readV n y)))
  else decide (G.Adj (p (readV n (x-n))) (p (readV n y)) ∧
    ¬ G.Adj (p (readV n (x-n+1))) (p (readV n y)))

noncomputable def bits (G : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) (i : Nat) : Bool :=
  let (x,y) := (E.inv (i/2)).unpair
  value G p x y != decide (i%2=1)

theorem bits_consistent (G : SimpleGraph (Fin n)) (s : Equiv.Perm (Fin n)) :
    Consistent (bits E G s) := by
  intro i hi
  have hdiv : (i ^^^ 1) / 2 = i / 2 := by rw [Nat.xor_div_two, show (1:Nat)/2=0 by decide, Nat.xor_zero]
  unfold bits at hi ⊢
  rw [hdiv]
  simp only [Nat.xor_mod_two_eq_one, show (1:Nat)%2=1 by decide, iff_true, decide_not] at hi ⊢
  exact (show ∀ b c : Bool, (b != c) = true → (b != !c) = false by decide) _ _ hi

theorem read_val (v : Fin n) : readV n v.val = v := by
  simp [readV, Nat.mod_eq_of_lt v.isLt]

theorem bits_pos {G : SimpleGraph (Fin n)} {s : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : G.Adj (s x) (s y)) : bits E G s (idx E x y) = true := by
  rcases le_total x.val y.val with hxy|hyx
  · simp [bits, idx, value, E.left, x.isLt, min_eq_left hxy, max_eq_right hxy, read_val, h]
  · simp [bits, idx, value, E.left, y.isLt, min_eq_right hyx, max_eq_left hyx, read_val, h.symm]

theorem bits_neg {G : SimpleGraph (Fin n)} {s : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : ¬G.Adj (s x) (s y)) : bits E G s (idx E x y + 1) = true := by
  have hs : ¬G.Adj (s y) (s x) := fun h' => h h'.symm
  have eq (i : Nat) : (2*i+1)/2=i := by omega
  have mod (i : Nat) : (2*i+1)%2=1 := by omega
  rcases le_total x.val y.val with hxy|hyx
  · simp [bits, idx, value, E.left, x.isLt, min_eq_left hxy, max_eq_right hxy, read_val, h, eq, mod]
  · simp [bits, idx, value, E.left, y.isLt, min_eq_right hyx, max_eq_left hyx, read_val, hs, eq, mod]


omit [NeZero n] in
def mark (G : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) (x y v : Fin n) :=
  G.Adj (p x) (p v) ∧ ¬G.Adj (p y) (p v)

theorem aux_bits {G : SimpleGraph (Fin n)} {p : Equiv.Perm (Fin n)} {x y v : Fin n}
    (h : x.val + 1 = y.val) (b : Bool) (hb : b = true ↔ mark G p x y v) :
    bits E G p (aux E x v + (if b then 0 else 1)) = true := by
  classical
  have eq (i : Nat) : (2*i+1)/2=i := by omega
  have md (i : Nat) : (2*i+1)%2=1 := by omega
  have hl : ¬n + x.val < n := by omega
  cases b <;> simp [bits,aux,E.left,value,hl,read_val,eq,md,h,mark] at hb ⊢ <;> tauto

def C4 (G : SimpleGraph (Fin n)) := ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 4

omit [NeZero n] in
theorem cycle4 {G : SimpleGraph (Fin n)} {x y z w : Fin n}
    (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj z w) (d : G.Adj w x)
    (hx : x ≠ z) (hy : y ≠ w) : C4 G := by
  refine ⟨x, .cons a (.cons b (.cons c (.cons d .nil))), ?_, rfl⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  exact ⟨by simp [isPath_def, hy, hx.symm, a.ne.symm, b.ne, c.ne, d.ne], by simp⟩

def valid (n : Nat) [NeZero n] (s c : Nat) : Bool :=
  let x := readV n (s % 32)
  let y := readV n (s / 32 % 32)
  let z := readV n (s / 1024 % 32)
  let w := readV n (s / 32768 % 32)
  if s / 1048576 = 1 then
    (List.finRange n).all fun v =>
      decide (v = x ∨ v = y ∨ v = z) || c.testBit (idx E x v)
  else
    decide (x ≠ z ∧ y ≠ w) &&
      c.testBit (idx E x y + 1) && c.testBit (idx E y z + 1) &&
      c.testBit (idx E z w + 1) && c.testBit (idx E w x + 1)

open scoped Classical in
theorem valid_sound {G : SimpleGraph (Fin n)} (hd : ∀ v, 3 ≤ G.degree v)
    (hn : ¬ C4 G) {p : Equiv.Perm (Fin n)}  {s c : Nat}
    (h : valid E n s c = true) : Sat (bits E G p) c := by
  unfold valid at h
  let x := readV n (s % 32)
  let y := readV n (s / 32 % 32)
  let z := readV n (s / 1024 % 32)
  let w := readV n (s / 32768 % 32)
  dsimp only at h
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
    · exact ⟨_,H,bits_pos E hr⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases a : G.Adj (p x) (p y)
    · by_cases b : G.Adj (p y) (p z)
      · by_cases e : G.Adj (p z) (p w)
        · by_cases f : G.Adj (p w) (p x)
          · exact (hn (cycle4 a b e f (p.injective.ne h.1.1.1.1.1) (p.injective.ne h.1.1.1.1.2))).elim
          · exact ⟨_, h.2, bits_neg E f⟩
        · exact ⟨_, h.1.2, bits_neg E e⟩
      · exact ⟨_, h.1.1.2, bits_neg E b⟩
    · exact ⟨_, h.1.1.1.2, bits_neg E a⟩

def C8 (G : SimpleGraph (Fin n)) := ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ p.length = 8

def eight (x y z w r t u v : Fin n) (c : Nat) : Bool :=
  decide ([y,z,w,r,t,u,v,x].Nodup) &&
    c.testBit (idx E x y + 1) && c.testBit (idx E y z + 1) &&
    c.testBit (idx E z w + 1) && c.testBit (idx E w r + 1) &&
    c.testBit (idx E r t + 1) && c.testBit (idx E t u + 1) &&
    c.testBit (idx E u v + 1) && c.testBit (idx E v x + 1)

theorem eight_sound {G : SimpleGraph (Fin n)} (hn : ¬C8 G) (p : Equiv.Perm (Fin n))
    (x y z w r t u v : Fin n) (c : Nat) (ok : eight E x y z w r t u v c) : Sat (bits E G p) c := by
  simp only [eight, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩
  by_contra h
  have edge {i j} (hb : c.testBit (idx E i j + 1) = true) : G.Adj (p i) (p j) :=
    Classical.byContradiction (fun he => h ⟨_,hb,bits_neg E he⟩)
  apply hn
  refine ⟨p x, .cons (edge h1) (.cons (edge h2) (.cons (edge h3) (.cons (edge h4)
    (.cons (edge h5) (.cons (edge h6) (.cons (edge h7) (.cons (edge h8) .nil))))))), ?_, rfl⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by simp⟩
  rw [isPath_def]
  exact h0.map p.injective


end TinyRup.Ordered
