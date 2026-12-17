module
public import SmallGraphsPowerCycles.Lemmas.SatOrderedInput
@[expose] public section
namespace TinyRup.Ordered
open SimpleGraph
variable {n : Nat} [NeZero n] (E : Encoder)

def symmetry (kind : ℕ) (x y k : Fin n) (c : Nat) : Bool :=
  decide (x.val + 1 = y.val ∧ k ≠ x ∧ k ≠ y) &&
    (if kind = 3 then
      c.testBit (idx E x k) && c.testBit (idx E y k + 1) &&
      (List.finRange n).all (fun t =>
          decide (k ≤ t ∨ t = x ∨ t = y) || c.testBit (aux E x t))
    else c.testBit (aux E x k + 1) &&
      (if kind = 4 then c.testBit (idx E x k) else c.testBit (idx E y k + 1)))

theorem sym_sound {G : SimpleGraph (Fin n)} {p : Equiv.Perm (Fin n)} (hp : VerifiedSat.Lex.Ordered G p)
    {kind c : Nat} {x y k : Fin n} (h : symmetry E kind x y k c) : Sat (bits E G p) c := by
  unfold symmetry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨he,hkx,hky⟩,h⟩ := h
  split at h
  · simp only [Bool.and_eq_true] at h
    by_cases hx : G.Adj (p x) (p k)
    · exact ⟨_,h.1.1,bits_pos E hx⟩
    by_cases hy : G.Adj (p y) (p k)
    · obtain ⟨t,ht,tx,ty,htm⟩ := hp x y (by omega) k hkx hky hx hy
      have ha := List.all_eq_true.mp h.2 t (List.mem_finRange _)
      simp only [Bool.or_eq_true,decide_eq_true_eq] at ha
      have ht' : mark G p x y t := htm
      exact ⟨_,ha.resolve_left (by omega),aux_bits E he true (by simp [ht'])⟩
    exact ⟨_,h.1.2,bits_neg E hy⟩
  · simp only [Bool.and_eq_true] at h
    by_cases hm : mark G p x y k
    · split at h
      · exact ⟨_,h.2,bits_pos E hm.1⟩
      · exact ⟨_,h.2,bits_neg E hm.2⟩
    exact ⟨_,h.1,aux_bits E he false (by simp [hm])⟩

/-- Check an input clause against its proposed origin. The cases encode degree or
four-cycle constraints, row comparisons and their auxiliaries, and eight-cycle blockers. -/
def check (n : Nat) [NeZero n] (s c : Nat) : Bool :=
  if s < 3145728 then valid E n s c else
  if s < 6291456 then
    symmetry E (s / 1048576) (readV n (s % 32)) (readV n (s / 32 % 32))
      (readV n (s / 1024 % 32)) c
  else
    eight E (readV n (s % 16)) (readV n (s / 16 % 16))
      (readV n (s / 256 % 16)) (readV n (s / 4096 % 16))
      (readV n (s / 65536 % 16)) (readV n (s / 1048576 % 16))
      (readV n (s / 16777216 % 16)) (readV n (s / 268435456 % 16)) c

open scoped Classical in
/-- A refutation suffices if every retained input is justified. No completeness
condition on the list of forbidden cycles is needed. -/
theorem force {base : Nat} {src db : Nat → Nat}
    (hg : ∀ i < base, check E n (src i) (db i) = true) (hu : Refuted db base)
    (G : SimpleGraph (Fin n)) (hd : ∀ v, 3 ≤ G.degree v) : C4 G ∨ C8 G := by
  by_cases h4 : C4 G
  · exact .inl h4
  right
  by_contra h8
  obtain ⟨p,hp⟩ := VerifiedSat.Lex.orderExists G
  apply hu (bits E G p) (bits_consistent E G p)
  intro i hi
  have h := hg i hi
  unfold check at h
  split at h
  · exact valid_sound E hd h4 h
  split at h
  · exact sym_sound E hp h
  exact eight_sound E h8 p _ _ _ _ _ _ _ _ _ h

def portion (n : Nat) [NeZero n] (src db : ℕ → ℕ) (lo len : Nat) : Bool :=
  (List.range len).all (fun j => check E n (src (Nat.add lo j)) (db (Nat.add lo j)))

theorem append {src db : ℕ → ℕ} {lo len : ℕ}
    (h : ∀ i < lo, check E n (src i) (db i) = true) (a : portion E n src db lo len) :
    ∀ i < lo + len, check E n (src i) (db i) = true := by
  intro i hi
  by_cases hl : i < lo
  · exact h i hl
  have hx := List.all_eq_true.mp a (i-lo) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le (by omega : lo ≤ i)] using hx

def perm (f : Nat → Nat) (n i : Nat) := if Nat.blt i n then f i else i

theorem leftInv {f g : Nat → Nat} {n : Nat}
    (h : (List.range n).all (fun i => Nat.beq (perm g n (perm f n i)) i)) :
    ∀ i, perm g n (perm f n i) = i := by
  intro i
  by_cases hi : i < n
  · exact Nat.beq_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  · simp [perm,Nat.blt_eq,hi]

end TinyRup.Ordered
