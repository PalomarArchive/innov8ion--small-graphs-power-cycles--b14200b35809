module

public import SmallGraphsPowerCycles.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

section

private def gadget : SimpleGraph (Fin 15) :=
  SimpleGraph.fromRel fun a b => (a,b) ∈ inside

private def neighbours (a : Fin 15) : List (Fin 15) :=
  ((inside.filter fun e => e.1 == a).map Prod.snd) ++
  ((inside.filter fun e => e.2 == a).map Prod.fst)

private theorem mem_neighbours {a b : Fin 15} (h : gadget.Adj a b) :
    b ∈ neighbours a := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, hab | hba⟩
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨(a,b), List.mem_filter.mpr ⟨hab, by simp⟩, rfl⟩))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨(b,a), List.mem_filter.mpr ⟨hba, by simp⟩, rfl⟩))

/-- Search for a walk to the target in exactly the given number of steps.
Only arrivals are recorded, so the last step may return to the start. -/
private def reaches (target : Fin 15) : ℕ → Fin 15 → List (Fin 15) → Bool
  | 0, a, _ => a == target
  | n+1, a, seen => (neighbours a).any fun b =>
      !(seen.contains b) && reaches target n b (b :: seen)

private theorem reaches_of_walk {a b : Fin 15} (p : gadget.Walk a b)
    (seen : List (Fin 15)) (hd : p.support.tail.Nodup)
    (fresh : ∀ y ∈ p.support.tail, y ∉ seen) : reaches b p.length a seen = true := by
  induction p generalizing seen with
  | nil => simp [reaches]
  | @cons a b c hab q ih =>
    simp only [support_cons, List.tail_cons] at hd fresh
    rw [length_cons, reaches, List.any_eq_true]
    refine ⟨b, mem_neighbours hab, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ih (b :: seen) hd.tail ?_⟩
    · simpa using fresh b (by simp)
    · have hb : b ∉ q.support.tail := by
        cases q with
        | nil => simp
        | cons _ _ => exact (List.nodup_cons.mp hd).1
      intro y hy h
      rcases List.mem_cons.mp h with rfl | hs
      · exact hb hy
      · exact fresh y (List.mem_of_mem_tail hy) hs

private theorem gadget_check :
    (List.finRange 15).all (fun a => !(reaches a 4 a []) && !(reaches a 8 a [])) = true := by
  decide +kernel

private theorem gadget_safe {a : Fin 15} (q : gadget.Walk a a) (hq : q.IsCycle) :
    q.length ≠ 4 ∧ q.length ≠ 8 ∧ q.length ≠ 16 ∧ q.length ≠ 32 := by
  have htest := List.all_eq_true.mp gadget_check a (List.mem_finRange _)
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at htest
  have hw := reaches_of_walk q [] hq.support_nodup (by simp)
  have hl : q.length ≤ 15 := by simpa using hq.length_le_natCard
  refine ⟨?_, ?_, by omega, by omega⟩
  · intro h
    rw [h, htest.1] at hw
    contradiction
  · intro h
    rw [h, htest.2] at hw
    contradiction

end

section

private theorem const_on_walk {V A : Type} {G : SimpleGraph V} {u v : V}
    (f : V → A) (p : G.Walk u v)
    (he : ∀ x y, s(x,y) ∈ p.edges → f x = f y) :
    ∀ y ∈ p.support, f y = f u := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    intro y hy
    rw [support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rfl
    · exact (ih (fun x z h => he x z (by simp [h])) y hy).trans (he a b (by simp)).symm

/-- A walk without links stays in one copy. Projection from its subgraph
to the gadget is therefore injective and preserves simple cycles. -/
private theorem project_cycle {x : Fin 30 × Fin 15} (p : (expansion true).Walk x x)
    (hp : p.IsCycle) (hn : ∀ e ∈ links true, s(e.1,e.2) ∉ p.edges) :
    ∃ q : gadget.Walk x.2 x.2, q.IsCycle ∧ q.length = p.length := by
  have he (y z : Fin 30 × Fin 15) (h : s(y,z) ∈ p.edges) :
      y.1 = z.1 ∧ gadget.Adj y.2 z.2 := by
    have hadj := p.adj_of_mem_edges h
    rw [expansion, SimpleGraph.fromRel_adj] at hadj
    rw [gadget, SimpleGraph.fromRel_adj]
    rcases hadj with ⟨hne, (⟨hf, hi⟩ | hl) | (⟨hf, hi⟩ | hl)⟩
    · exact ⟨hf, fun hs => hne (Prod.ext hf hs), .inl hi⟩
    · exact (hn (y,z) hl h).elim
    · exact ⟨hf.symm, fun hs => hne (Prod.ext hf.symm hs), .inr hi⟩
    · exact (hn (z,y) hl (Sym2.eq_swap ▸ h)).elim
  have hall := const_on_walk Prod.fst p (fun y z h => (he y z h).1)
  have hf (y : p.toSubgraph.verts) : y.val.1 = x.1 := hall _ (p.mem_verts_toSubgraph.mp y.prop)
  let f : p.toSubgraph.coe →g gadget := ⟨fun y => y.val.2, fun {y z} h =>
    (he y.val z.val (adj_toSubgraph_iff_mem_edges.mp h)).2⟩
  have fi : Function.Injective f := fun a b h =>
    Subtype.ext (Prod.ext ((hf a).trans (hf b).symm) h)
  refine ⟨p.mapToSubgraph.map f, IsCycle.map fi (isCycle_mapToSubgraph.mpr hp), ?_⟩
  rw [length_map]
  have hr := congrArg Walk.length p.map_mapToSubgraph_hom
  rw [length_map] at hr
  exact hr

end

/-- In the repaired expansion a simple cycle using no link has length other
than 4, 8, 16 or 32. -/
theorem internalSafe {x : Fin 30 × Fin 15} (p : (expansion true).Walk x x)
    (hp : p.IsCycle)
    (hn : ∀ e ∈ links true, s(e.1,e.2) ∉ p.edges) :
    p.length ≠ 4 ∧ p.length ≠ 8 ∧ p.length ≠ 16 ∧ p.length ≠ 32 := by
  obtain ⟨q, hq, hlen⟩ := project_cycle p hp hn
  rw [← hlen]
  exact gadget_safe q hq

end SmallGraphsPowerCycles
