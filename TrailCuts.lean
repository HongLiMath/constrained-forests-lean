import CappedSearch
/-! The actual weighted graph for the near-cut enumeration consists
of all trails (including inert loops) and the one virtual link. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Off Kruskal Near Planar
structure Engine (I : Instance) where
  search : CutSolver (Node I.n)
  solve : Solvers (Pin I) I.n
  root : I.Vertex
variable {I : Instance} (H : I.TrailSystem) (M : Engine I)
structure Ready : Prop where
  search : MinSource M.search
  solve : M.solve.Sound
  bg : BenczurGoemans
  root : H.P M.root = true

def graph (a : I.Vertex) : Graph I.n :=
  ⟨some a,none,H.extra⟩::H.G.map (fun p => ⟨p.src,p.dst,I.copySize⟩)
def smallCuts := Near.capped H.P (H.graph M.root) M.search
def small (X : I.Cut) := sub X H.P ∧ (∃ i, X i = true) ∧ H.augmented M.root X ≤ 11/5

theorem graph_cost (a : I.Vertex) (X : I.Cut) :
    ConstrainedForest.boundary (H.graph a) (up X) = H.augmented a X := by
  rw [ConstrainedForest.boundary,graph,rs_cons,rs_map,augmented,degree,Off.size,rs_mul,Rat.mul_comm _ I.copySize]
  simp [up,Rat.add_comm]
  rfl
variable {H M} {X : I.Cut} {a : I.Vertex}
theorem Protected.suitable (h : H.Protected) (ha : H.P a = true) :
    Suitable H.P (H.graph a) := by
  constructor
  · intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact H.extra_nonneg
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
    exact Rat.le_of_lt I.copy_pos
  · intro e he hd
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨ha,rfl⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact h.complete p hp hd
  · rintro X hx ⟨i,hi⟩
    rw [graph_cost]
    exact H.aug_lower h ha ⟨i,hx i hi,hi⟩

variable (h : H.Protected) (hm : H.Ready M)
include h hm
theorem Protected.in_small : X ∈ H.smallCuts M ↔ H.small M X := by
  rw [smallCuts,capped_eq M.search (h.suitable hm.root) hm.bg ⟨_,hm.root⟩,listed (h.suitable hm.root) hm.search,NearCut,graph_cost]
  rfl
theorem Protected.cut_tree : Tree H.P (H.smallCuts M) := by
  rw [smallCuts,capped_eq M.search (h.suitable hm.root) hm.bg ⟨_,hm.root⟩]
  exact ((h.suitable hm.root).polygons hm.search hm.bg ⟨_,hm.root⟩).1
theorem Protected.cut_bound : (H.smallCuts M).length ≤ (I.n+1)^2 := by
  rw [smallCuts,capped_eq M.search (h.suitable hm.root) hm.bg ⟨_,hm.root⟩]
  exact ((h.suitable hm.root).polygons hm.search hm.bg ⟨_,hm.root⟩).2
end ConstrainedForest.Instance.TrailSystem
