module
public import Std
@[expose] public section

namespace TinyRup

/-- Consecutive bits encode positive and negative literals of the same variable. -/
def Sat (a : Nat → Bool) (c : Nat) : Prop := ∃ i, c.testBit i = true ∧ a i = true

def Consistent (a : Nat → Bool) : Prop := ∀ i, a i = true → a (i ^^^ 1) = false

def sub (x y : Nat) : Bool := Nat.beq (Nat.land x y) x

theorem mono {a : Nat → Bool} {x y : Nat} (hs : Sat a x) (h : sub x y) : Sat a y := by
  rw [sub, Nat.beq_eq] at h
  obtain ⟨i, hi, ht⟩ := hs
  have hh := congrArg (fun z => Nat.testBit z i) h
  change (x &&& y).testBit i = x.testBit i at hh
  simp only [Nat.testBit_and, hi, Bool.true_and] at hh
  exact ⟨i, hh, ht⟩

theorem extend {a : Nat → Bool} {x y p : Nat} (ha : Consistent a)
    (hx : Sat a x) (h : sub x (Nat.lor y (Nat.shiftLeft 1 p)))
    (hy : Sat a (Nat.lor y (Nat.shiftLeft 1 (Nat.xor p 1)))) : Sat a y := by
  obtain ⟨i,hi,ht⟩ := mono hx h
  obtain ⟨j,hj,hu⟩ := hy
  change (y ||| (1 <<< p)).testBit i = true at hi
  change (y ||| (1 <<< (p ^^^ 1))).testBit j = true at hj
  simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at hi hj
  rcases hi with hh|rfl
  · exact ⟨i, hh, ht⟩
  rcases hj with hh|rfl
  · exact ⟨j, hh, hu⟩
  simp [ha _ ht] at hu

/-- The low 12 bits contain a literal and the next 32 the index of a prior clause.
The last reference requires no pivot and is stored directly. -/
def rup (db : Nat → Nat) (i : Nat) : Nat → Nat → Nat → Bool
  | 0, h, c => Nat.ble (Nat.add h 1) i && sub (db h) c
  | n+1, h, c =>
    let p := Nat.mod h 4096
    let j := Nat.mod (Nat.shiftRight h 12) 4294967296
    Nat.ble (Nat.add j 1) i &&
      sub (db j) (Nat.lor c (Nat.shiftLeft 1 p)) &&
      rup db i n (Nat.shiftRight h 44) (Nat.lor c (Nat.shiftLeft 1 (Nat.xor p 1)))

theorem rup_sound {a : Nat → Bool} (ha : Consistent a) {db : Nat → Nat} {i : Nat}
    (hs : ∀ j, j < i → Sat a (db j)) (n h c : Nat) (ok : rup db i n h c) : Sat a c := by
  induction n generalizing h c with
  | zero =>
    simp only [rup, Bool.and_eq_true, Nat.ble_eq] at ok
    exact mono (hs h ok.1) ok.2
  | succ n ih =>
    simp only [rup, Bool.and_eq_true, Nat.ble_eq] at ok
    exact extend ha (hs _ ok.1.1) ok.1.2 (ih _ _ ok.2)

def step (db proof : Nat → Nat) (i : Nat) : Bool :=
  let hints := proof i
  rup db i (Nat.mod hints 65536) (Nat.shiftRight hints 16) (db i)

def batch (db proof : Nat → Nat) (lo len : Nat) : Bool :=
  (List.range len).all (fun j => step db proof (Nat.add lo j))

theorem batch_sound {a : Nat → Bool} (ha : Consistent a) {db proof : Nat → Nat}
    {lo len : Nat} (prev : ∀ j, j < lo → Sat a (db j)) (ok : batch db proof lo len) :
    ∀ j, j < lo + len → Sat a (db j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hl : i < lo
    · exact prev i hl
    have hh := List.all_eq_true.mp ok (i-lo) (List.mem_range.mpr (by omega))
    change step db proof (lo + (i-lo)) = true at hh
    rw [Nat.add_sub_of_le (by omega)] at hh
    exact rup_sound ha (fun j hj => ih j hj (by omega)) _ _ _ hh

def Refuted (db : Nat → Nat) (base : Nat) : Prop :=
  ∀ a, Consistent a → (∀ j, j < base → Sat a (db j)) → False

theorem refuted {db : Nat → Nat} {base len : Nat}
    (pf : ∀ a, Consistent a → (∀ j, j < base → Sat a (db j)) →
      ∀ j, j < len+1 → Sat a (db j))
    (last : db len = 0) : Refuted db base := by
  intro a ha hs
  obtain ⟨i,hi,_⟩ := pf a ha hs len (Nat.lt_succ_self _)
  simp [last] at hi

end TinyRup
