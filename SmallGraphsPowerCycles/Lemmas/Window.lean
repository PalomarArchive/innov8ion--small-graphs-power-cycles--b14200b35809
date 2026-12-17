module

public import SmallGraphsPowerCycles.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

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
private abbrev embedCopy (x : V) : H x →g replaceGraph B H portAt :=
  ⟨fun i => (x,i), fun h => Or.inl ⟨rfl,h⟩⟩

private def liftedLink (e : Sym2 V) : Sym2 (V × W) :=
  Sym2.lift ⟨fun x y => s((x,portAt x y),(y,portAt y x)), fun _ _ => Sym2.eq_swap⟩ e

private theorem visits [DecidableEq V] {u v : V} (p : B.Walk u v) (x : V) :
    (p.edges.filter fun e => decide (x ∈ e)).length + (if x = v then 1 else 0) =
      2 * p.support.tail.count x + (if x = u then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    rw [edges_cons, List.filter_cons, support_cons, List.tail_cons, ← q.cons_tail_support,
        List.count_cons]
    have hab := h.ne
    by_cases ha : x = a
    · subst a
      simp [Sym2.mem_iff, hab, Ne.symm hab] at ih ⊢
      omega
    by_cases hb : x = b
    · subst b
      simp [Sym2.mem_iff, ha] at ih ⊢
      omega
    simp [Sym2.mem_iff, ha, hb, Ne.symm hb] at ih ⊢
    omega

private theorem circuit_cubic [B.LocallyFinite] (hB : B.IsRegularOfDegree 3)
    {a : V} {p : B.Walk a a} (hp : p.IsCircuit) : p.IsCycle := by
  classical
  refine ⟨hp, List.nodup_iff_count_le_one.mpr ?_⟩
  intro x
  let l := p.edges.filter fun e => decide (x ∈ e)
  have hsub : l.toFinset ⊆ B.incidenceFinset x := by
    intro e he
    obtain ⟨hm,hx⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    exact mem_incidenceFinset.mpr ⟨p.edges_subset_edgeSet hm, of_decide_eq_true hx⟩
  have hb := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hp.edges_nodup.filter _), card_incidenceFinset_eq_degree,
    hB x] at hb
  have hv := visits B p x
  omega

private theorem projectPath {u v : V × W} (p : (replaceGraph B H portAt).Walk u v)
    {a : W} (r : (H u.1).Walk a u.2)
    (hp : ((r.map (embedCopy B H portAt u.1)).append p).IsPath) :
    ∃ q : B.Walk u.1 v.1, pathSum H portAt q a v.2 (r.length + p.length) ∧
      (q.edges.map (liftedLink portAt)).Sublist p.edges := by
  induction p generalizing a with
  | nil =>
    have hp := hp.of_append_left
    exact ⟨.nil, by rw [pathSum]; exact ⟨r, hp.of_map, by simp⟩, .slnil⟩
  | @cons u v z h p ih =>
    rcases u with ⟨x,i⟩
    rcases v with ⟨y,j⟩
    have hh := h
    change (x = y ∧ (H x).Adj i j) ∨
      B.Adj x y ∧ i = portAt x y ∧ j = portAt y x at hh
    rcases hh with ⟨rfl,hij⟩ | ⟨hxy,rfl,rfl⟩
    · let r' := r.append hij.toWalk
      have hp' : ((r'.map (embedCopy B H portAt x)).append p).IsPath := by
        unfold r'
        rw [map_append, ← append_assoc]
        exact hp
      obtain ⟨q,hq,he⟩ := ih r' hp'
      exact ⟨q, by simpa [r', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hq, he.cons _⟩
    · have ht := hp.of_append_right.of_cons
      obtain ⟨q,hq,he⟩ := ih .nil ht
      refine ⟨.cons hxy q, ?_, he.cons_cons _⟩
      rw [pathSum]
      exact ⟨r, hp.of_append_left.of_map, _, hq, by simp; omega⟩

private theorem liftPath {x y : V} (q : B.Walk x y) (hq : q.IsPath)
    {a b : W} {n : ℕ} (h : pathSum H portAt q a b n) :
    ∃ p : (replaceGraph B H portAt).Walk (x,a) (y,b), p.IsPath ∧ p.length = n ∧
      q.length ≤ n ∧ ∀ z ∈ p.support, z.1 ∈ q.support := by
  induction q generalizing a n with
  | @nil x =>
    rw [pathSum] at h
    obtain ⟨r,hr,rfl⟩ := h
    refine ⟨r.map (embedCopy B H portAt x), hr.map (fun _ _ he => congrArg Prod.snd he),
      length_map _ _, by simp, ?_⟩
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact List.mem_singleton.mpr rfl
  | @cons x y z hxy q ih =>
    rw [pathSum] at h
    obtain ⟨r,hr,m,hm,rfl⟩ := h
    obtain ⟨hq,hn⟩ := (cons_isPath_iff _ _).mp hq
    obtain ⟨p,hp,hl,hb,hs⟩ := ih hq hm
    let f := embedCopy B H portAt x
    have he : (replaceGraph B H portAt).Adj (x,portAt x y) (y,portAt y x) := .inr ⟨hxy,rfl,rfl⟩
    refine ⟨(r.map f).append (.cons he p), ?_, ?_, ?_, ?_⟩
    · rw [isPath_append]
      refine ⟨hr.map (fun _ _ eq => congrArg Prod.snd eq), by simpa using hp, ?_⟩
      rw [Walk.support_map, support_cons, List.tail_cons]
      intro u hu hu'
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      exact hn (hs _ hu')
    · simp only [length_append, length_map, length_cons]; omega
    · rw [length_cons]; omega
    · intro u hu
      rw [support_append, Walk.support_map, support_cons, List.tail_cons, List.mem_append] at hu
      rw [support_cons, List.mem_cons]
      rcases hu with hu|hu
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
        exact .inl rfl
      · exact .inr (hs _ hu)

/-- A base cycle is cut at its first edge y–x. The remaining simple path
visits every copy once, from the incoming port at x to the outgoing port at y. -/
@[expose] def window (n : ℕ) : Prop :=
  ∃ (x y : V) (h : B.Adj y x) (q : B.Walk x y), (q.cons h).IsCycle ∧
    ∃ m, pathSum H portAt q (portAt x y) (portAt y x) m ∧ n = m + 1

private theorem projectCut [B.LocallyFinite] (hB : B.IsRegularOfDegree 3)
    {x y : V} (h : B.Adj y x)
    (p : (replaceGraph B H portAt).Walk (x,portAt x y) (y,portAt y x))
    (hp : p.IsPath) (he : s((y,portAt y x),(x,portAt x y)) ∉ p.edges) :
    window B H portAt (p.length + 1) := by
  obtain ⟨q,hq,hs⟩ := projectPath B H portAt p .nil hp
  refine ⟨x,y,h,q,circuit_cubic B hB ⟨?_, by simp⟩, _, hq, by simp⟩
  apply (isTrail_def _).mpr
  apply List.Nodup.of_map (liftedLink portAt)
  rw [edges_cons, List.map_cons, List.nodup_cons]
  exact ⟨fun ht => he (hs.subset ht), hp.edges_nodup.sublist hs⟩

private theorem liftWindow {n : ℕ} (h : window B H portAt n) :
    hasCycle (replaceGraph B H portAt) n := by
  obtain ⟨x,y,h,q,hq,m,hm,rfl⟩ := h
  obtain ⟨p,hp,hl,hb,_⟩ := liftPath B H portAt q ((cons_isCycle_iff _ _).mp hq).1 hm
  have he : (replaceGraph B H portAt).Adj (y,portAt y x) (x,portAt x y) := .inr ⟨h,rfl,rfl⟩
  refine ⟨_,.cons he p,isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hp, ?_⟩,
    by simp [hl]⟩
  have hh := (isCycle_iff_isPath_tail_and_le_length.mp hq).2
  rw [length_cons] at hh ⊢
  omega
private theorem pathNoEdge {G : SimpleGraph V} {u v w : V} (p : G.Walk w w)
    (hp : p.IsCycle) (he : s(u,v) ∈ p.edges) :
    ∃ q : G.Walk v u, q.IsPath ∧ s(u,v) ∉ q.edges ∧ q.length + 1 = p.length := by
  classical
  have aux : ∀ c : G.Walk u u, c.IsCycle → c.snd = v → c.length = p.length →
      ∃ q : G.Walk v u, q.IsPath ∧ s(u,v) ∉ q.edges ∧ q.length + 1 = p.length := by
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


/-- The window lemma. Every simple cycle either stays inside a copy or
is obtained by choosing a base cycle and a simple path at every visit.
The port function only matters on adjacent pairs. -/
theorem windowLemma [B.LocallyFinite] (hB : B.IsRegularOfDegree 3) (n : ℕ) :
    hasCycle (replaceGraph B H portAt) n ↔ (∃ x, hasCycle (H x) n) ∨ window B H portAt n := by
  constructor
  · rintro ⟨x,p,hp,rfl⟩
    by_cases cross : ∃ y z, s(y,z) ∈ p.edges ∧ y.1 ≠ z.1
    · obtain ⟨⟨y,i⟩,⟨z,j⟩,he,hd⟩ := cross
      have hadj := p.adj_of_mem_edges he
      change (y = z ∧ (H y).Adj i j) ∨
        B.Adj y z ∧ i = portAt y z ∧ j = portAt z y at hadj
      obtain ⟨hyz,rfl,rfl⟩ := hadj.resolve_left (fun e => hd e.1)
      obtain ⟨r,hr,hn,hl⟩ := pathNoEdge p hp he
      exact .inr (hl ▸ projectCut B H portAt hB hyz r hr hn)
    · push Not at cross
      have hall := const_on_walk Prod.fst p cross
      have hf (y : p.toSubgraph.verts) : y.val.1 = x.1 := hall _ (p.mem_verts_toSubgraph.mp y.prop)
      have ha {y z : p.toSubgraph.verts} (h : p.toSubgraph.coe.Adj y z) :
          (H x.1).Adj y.val.2 z.val.2 := by
        have hh := p.adj_of_mem_edges (adj_toSubgraph_iff_mem_edges.mp h)
        rw [← hf y]
        exact (hh.resolve_right (fun h' => h'.1.ne ((hf y).trans (hf z).symm))).2
      let f : p.toSubgraph.coe →g H x.1 := ⟨fun y => y.val.2, ha⟩
      have fi : Function.Injective f := fun a b h =>
        Subtype.ext (Prod.ext ((hf a).trans (hf b).symm) h)
      refine .inl ⟨x.1,_,p.mapToSubgraph.map f,IsCycle.map fi (isCycle_mapToSubgraph.mpr hp),?_⟩
      rw [length_map]
      have hr := congrArg Walk.length p.map_mapToSubgraph_hom
      rw [length_map] at hr
      exact hr
  · rintro (⟨x,i,p,hp,rfl⟩|h)
    · exact ⟨_,p.map (embedCopy B H portAt x),hp.map (fun _ _ e => congrArg Prod.snd e),
        length_map _ _⟩
    · exact liftWindow B H portAt h

end SmallGraphsPowerCycles
