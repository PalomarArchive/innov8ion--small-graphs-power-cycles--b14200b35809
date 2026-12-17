module
public import SmallGraphsPowerCycles.Lemmas.SatRup
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Order.PiLex
public import Mathlib.Data.Fintype.Perm
@[expose] public section
namespace VerifiedSat.Lex
open SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Compare rows i and j lexicographically, skipping their two columns. -/
def Ordered (G : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → ∀ k : Fin n, k ≠ i → k ≠ j →
    ¬ G.Adj (p i) (p k) → G.Adj (p j) (p k) →
    ∃ t < k, t ≠ i ∧ t ≠ j ∧ G.Adj (p i) (p t) ∧ ¬ G.Adj (p j) (p t)

/-- Every graph has a labelling with ordered rows. Maximize the adjacency matrix,
then compare it with the result of interchanging two labels. -/
theorem orderExists (G : SimpleGraph (Fin n)) : ∃ p, Ordered G p := by
  let A := fun (p : Equiv.Perm (Fin n)) (x y : Fin n) =>
    if G.Adj (p x) (p y) then (1:ℕ) else 0
  let score := fun p => toLex (fun x => toLex (A p x))
  obtain ⟨p,_,maximal⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  refine ⟨p,?_⟩
  intro i j hij k ki kj no yes
  let S := Finset.univ.filter (fun t => t ≠ i ∧ t ≠ j ∧ ¬ G.Adj (p i) (p t) ∧ G.Adj (p j) (p t))
  have km : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,kj,no,yes⟩
  obtain ⟨l,hm,hmin⟩ := Finset.exists_min_image S id ⟨k,km⟩
  obtain ⟨li,lj,ni,yj⟩ := (Finset.mem_filter.mp hm).2
  by_contra bad
  have prev (v : Fin n) (hv : v < l) (vi : v ≠ i) (vj : v ≠ j) : A p i v = A p j v := by
    by_cases h : G.Adj (p i) (p v)
    · have hs : G.Adj (p j) (p v) := by
        by_contra hn
        exact bad ⟨v,lt_of_lt_of_le hv (hmin _ km),vi,vj,h,hn⟩
      simp [A,h,hs]
    · have hs : ¬ G.Adj (p j) (p v) := fun hj =>
        (not_le.mpr hv) (hmin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vi,vj,h,hj⟩))
      simp [A,h,hs]
  let q := (Equiv.swap i j).trans p
  have qi : q i = p j := by simp [q]
  have qj : q j = p i := by simp [q]
  have fixed (v : Fin n) (vi : v ≠ i) (vj : v ≠ j) : q v = p v := by
    simp [q, Equiv.swap_apply_of_ne_of_ne vi vj]
  have symmetric (s : Equiv.Perm (Fin n)) (x y : Fin n) : A s x y = A s y x := by
    unfold A; rw [G.adj_comm (u := s x) (v := s y)]
  have diff : A p i l < A q i l := by simp [A,qi,fixed _ li lj,ni,yj]
  have row (v : Fin n) (vi : v < i) (vl : v < l) : toLex (A p v) = toLex (A q v) := by
    have vj := vi.trans hij
    have eq := prev v vl vi.ne vj.ne
    rw [symmetric p i v, symmetric p j v] at eq
    apply congrArg toLex
    funext w
    have fv := fixed v vi.ne vj.ne
    by_cases wi : w = i
    · subst w; simpa [A,fv,qi] using eq
    by_cases wj : w = j
    · subst w; simpa [A,fv,qj] using eq.symm
    simp [A,fv,fixed w wi wj]
  apply (not_lt.mpr (maximal q (Finset.mem_univ _)))
  rcases lt_or_gt_of_ne li with h|h
  · refine ⟨l,fun v vl => row v (vl.trans h) vl,i,?_,?_⟩
    · intro v vi
      change A p l v = A q l v
      simp [A,fixed l li lj,fixed v vi.ne (vi.trans hij).ne]
    · change A p l i < A q l i; rw [symmetric p l i, symmetric q l i]; exact diff
  · refine ⟨i,fun v vi => row v vi (vi.trans h),l,?_,diff⟩
    intro v vl
    change A p i v = A q i v
    by_cases vi : v = i
    · subst v; simp [A]
    by_cases vj : v = j
    · subst v; rw [symmetric q i j]; simp [A,qj,qi]
    simpa [A,qi,fixed v vi vj] using prev v vl vi vj
end VerifiedSat.Lex
