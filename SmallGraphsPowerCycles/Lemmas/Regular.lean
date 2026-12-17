module

public import SmallGraphsPowerCycles.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

section

/-- Scan the short edge lists in both directions rather than testing every
possible vertex for adjacency. -/
private def incident {α : Type} [DecidableEq α] (edges : List (α × α)) (x : α) : List α :=
  ((edges.filter fun e => e.1 == x).map Prod.snd) ++
  ((edges.filter fun e => e.2 == x).map Prod.fst)

private theorem mem_incident {α : Type} [DecidableEq α] (edges : List (α × α)) (x y : α) :
    y ∈ incident edges x ↔ (x,y) ∈ edges ∨ (y,x) ∈ edges := by
  simp [incident, List.mem_map, List.mem_filter, Prod.exists, and_assoc]

/-- Neighbours in the same copy and endpoints of links at this vertex,
with duplicates and the vertex itself removed. -/
private def adjacentVertices (x : Fin 30 × Fin 15) : Finset (Fin 30 × Fin 15) :=
  (((incident inside x.2).map (fun i => (x.1,i))) ++
    incident (links true) x).toFinset.erase x

private theorem mem_adjacentVertices (x y : Fin 30 × Fin 15) :
    y ∈ adjacentVertices x ↔ (expansion true).Adj x y := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  simp only [adjacentVertices, Finset.mem_erase, List.mem_toFinset, List.mem_append,
    List.mem_map, Prod.mk.injEq, mem_incident, expansion, SimpleGraph.fromRel_adj]
  simp only [← and_assoc, exists_eq_right]
  grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem count_neighbors :
    ∀ i : Fin 30, ∀ a : Fin 15, (adjacentVertices (i,a)).card = 3 := by
  decide +kernel

end

open scoped Classical in
/-- Every vertex of the Appendix A expansion has exactly three neighbours. -/
theorem cubic : (expansion true).IsRegularOfDegree 3 := by
  intro x
  rw [← card_neighborFinset_eq_degree]
  have h : (expansion true).neighborFinset x = adjacentVertices x := by
    ext y
    exact ((expansion true).mem_neighborFinset x y).trans (mem_adjacentVertices x y).symm
  rw [h]
  exact count_neighbors x.1 x.2

end SmallGraphsPowerCycles
