module

public import SmallGraphsPowerCycles.Defs
public import SmallGraphsPowerCycles.Lemmas.Labels
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

private abbrev V := Fin 30 × Fin 15

/-- Decode a six-bit nonnegative potential for a vertex. No property
of this encoding is needed. The inequalities concern the decoded values. -/
private def value (d : Nat) (x : V) : Nat :=
  Nat.mod (Nat.shiftRight d (Nat.mul 6 (Nat.add (Nat.mul 15 x.1.val) x.2.val))) 64

private def close (d : Nat) (x y : V) : Bool :=
  Nat.ble (value d x) (Nat.add (value d y) 1) &&
  Nat.ble (value d y) (Nat.add (value d x) 1)

/-- Check the gap across the chosen link and Lipschitz bounds elsewhere. -/
private def good (d : Nat) (e : V × V) : Bool :=
  Nat.ble (Nat.add (value d e.1) 33) (value d e.2) &&
  (List.finRange 30).all (fun i => inside.all fun a => close d (i,a.1) (i,a.2)) &&
  (links true).all (fun f => e == f || close d f.1 f.2)

private def check : List (V × V) → List Nat → Bool
  | [], [] => true
  | e :: es, d :: ds => good d e && check es ds
  | _, _ => false

private theorem obtain_row {es : List (V × V)} {ds : List Nat}
    (h : check es ds = true) (e : V × V) (he : e ∈ es) : ∃ d, good d e = true := by
  induction es generalizing ds with
  | nil => simp at he
  | cons a as ih =>
    cases ds with
    | nil => simp [check] at h
    | cons b bs =>
      rw [check, Bool.and_eq_true] at h
      rcases List.mem_cons.mp he with rfl | hm
      · exact ⟨b,h.1⟩
      · exact ih h.2 hm

private theorem bound {d : Nat} {e : V × V} (h : good d e = true)
    {x y : V} (ha : (expansion true).Adj x y) (hne : s(x,y) ≠ s(e.1,e.2)) :
    value d x ≤ value d y + 1 := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  have same (a b : V) (heq : a.1 = b.1) (hm : (a.2,b.2) ∈ inside) : close d a b = true := by
    have hh := h.1.2 a.1 (List.mem_finRange _) (a.2,b.2) hm
    change close d (a.1,a.2) (a.1,b.2) = true at hh
    have eq : (a.1,b.2) = b := Prod.ext heq rfl
    rw [eq] at hh
    exact hh
  have diff (a b : V) (hm : (a,b) ∈ links true) (hne' : s(a,b) ≠ s(e.1,e.2)) :
      close d a b = true := by
    have hh := h.2 (a,b) hm
    rw [Bool.or_eq_true, beq_iff_eq] at hh
    rcases hh with rfl | hh
    · exact (hne' rfl).elim
    · exact hh
  have hxy : close d x y = true ∨ close d y x = true := by
    rcases (SimpleGraph.fromRel_adj _ _ _).mp ha with ⟨_, (⟨h1,h2⟩ | hm) | (⟨h1,h2⟩ | hm)⟩
    · exact .inl (same x y h1 h2)
    · exact .inl (diff x y hm hne)
    · exact .inr (same y x h1 h2)
    · exact .inr (diff y x hm (by rwa [Sym2.eq_swap]))
  simp only [close, Bool.and_eq_true, Nat.ble_eq] at hxy
  exact hxy.elim And.left And.right

private theorem walkCost {u v : V} (f : V → ℕ) (p : (expansion true).Walk u v)
    (he : ∀ x y, s(x,y) ∈ p.edges → f x ≤ f y + 1) :
    f u ≤ f v + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have h := ih (fun x z h => he x z (by simp [h]))
    have := he a b (by simp)
    rw [length_cons]
    omega

private theorem pathNoEdge {u v w : V} (p : (expansion true).Walk w w)
    (hp : p.IsCycle) (he : s(u,v) ∈ p.edges) :
    ∃ q : (expansion true).Walk v u, q.IsPath ∧ s(u,v) ∉ q.edges ∧ q.length + 1 = p.length := by
  classical
  have aux : ∀ c : (expansion true).Walk u u, c.IsCycle → c.snd = v → c.length = p.length →
      ∃ q : (expansion true).Walk v u, q.IsPath ∧ s(u,v) ∉ q.edges ∧ q.length + 1 = p.length := by
    intro c hc hcv hl
    subst v
    have ht := (cons_isCycle_iff c.tail (c.adj_snd hc.not_nil)).mp (by rw [cons_tail_eq _ hc.not_nil]; exact hc)
    exact ⟨c.tail, ht.1, ht.2, (length_tail_add_one hc.not_nil).trans hl⟩
  have h := p.fst_mem_support_of_mem_edges he
  let c := p.rotate u h
  have hc : c.IsCycle := hp.rotate h
  have he' : s(u,v) ∈ c.edges := (p.rotate_edges u h).perm.mem_iff.mpr he
  have hv : v ∈ c.toSubgraph.neighborSet u := adj_toSubgraph_iff_mem_edges.mpr he'
  rw [hc.neighborSet_toSubgraph_endpoint, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with ha|hb
  · exact aux c hc ha.symm (p.length_rotate u h)
  · exact aux c.reverse hc.reverse (by simpa [snd,penultimate,getVert_reverse] using hb.symm)
      (by simp [c])

private theorem detour {x : V} (p : (expansion true).Walk x x) (hp : p.IsCycle)
    (e : V × V) (he : s(e.1,e.2) ∈ p.edges)
    {d : Nat} (hd : good d e = true) : 34 ≤ p.length := by
  obtain ⟨q,_,hq,hl⟩ := pathNoEdge p hp he
  have hw := walkCost (value d) q (fun a b hm =>
    bound hd (q.adj_of_mem_edges hm) (fun h => hq (h ▸ hm)))
  simp only [good, Bool.and_eq_true, Nat.ble_eq] at hd
  have gap : value d e.1 + 33 ≤ value d e.2 := hd.1.1
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem verified : check (links true) labels = true := by decide +kernel

/-- Replacing the first row by zero destroys its endpoint gap. -/
private theorem rejectZero : check (links true) (0 :: labels.tail) = false := by decide +kernel

/-- A simple cycle using a link has at least 34 edges. -/
theorem externalLong {x : Fin 30 × Fin 15} (p : (expansion true).Walk x x)
    (hp : p.IsCycle) (e : (Fin 30 × Fin 15) × (Fin 30 × Fin 15))
    (hm : e ∈ links true) (he : s(e.1,e.2) ∈ p.edges) : 34 ≤ p.length := by
  obtain ⟨_, hd⟩ := obtain_row verified e hm
  exact detour p hp e he hd

end SmallGraphsPowerCycles
