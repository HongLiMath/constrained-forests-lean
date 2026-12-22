import TradeCost
/-! Purchased stars may use physical vertices of the strip core. Each ray uses its road in the post-purchase chart. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open BSet Kruskal Off Strata FG TrailSystem TrailSystem.Trades
variable {I : Instance} (w : I.Site) (v : I.Vertex) (M : Engine I) (cut : I.PinCut)
    (r : SplitOne) (G T : Graph I.Vertex)

def rays := I.unionEdges T (fun e => (w.post v).C.road e.1 e.2)
def offerBoth := cup (w.offerGraph v M cut r G) (w.rays v T)

namespace Focus
variable {w v M cut r G T} {b : I.Batch}
    (h : w.Focus v b) (hm : I.MinPins w.y cut)
include h hm

theorem ray_vertices (ht : Supported (verts (w.trails v cut r).K) T)
    {i : Edge I.Vertex} (hi : i ∈ T) :
    (w.space v).V i.1=true ∧ (w.space v).V i.2=true :=
  ⟨h.core_in_space hm _ (mem_verts.mp (ht _ hi).1),
   h.core_in_space hm _ (mem_verts.mp (ht _ hi).2)⟩

theorem ray_allowed (ht : Supported (verts (w.trails v cut r).K) T) :
    sub (w.rays v T) (w.available v) := by
  intro e he
  obtain ⟨i,hi,hh⟩ := I.union_mem.mp he
  obtain ⟨h1,h2⟩ := h.ray_vertices hm ht hi
  exact h.post_paid.valid.support h1 h2 _ hh

theorem ray_cost (ht : Supported (verts (w.trails v cut r).K) T) :
    I.cost (w.rays v T) ≤ rs T (actualFee (w.nowD v)) := by
  apply Rat.le_trans (I.union_cost T _)
  apply rs_mono
  intro i hi
  obtain ⟨h1,h2⟩ := h.ray_vertices hm ht hi
  exact h.post_paid.valid.length h1 h2

theorem ray_cut {X : I.Cut} (ht : Supported (verts (w.trails v cut r).K) T)
    (hx : I.misses (w.offerBoth v M cut r G T) X) : Stable T X := by
  intro i hi
  obtain ⟨h1,h2⟩ := h.ray_vertices hm ht hi
  have hb : sub (w.post v).F (w.offerGraph v M cut r G) := inl_sub _ _
  have he := I.union_contains (F:=fun i : Edge I.Vertex => (w.post v).C.road i.1 i.2) hi
  exact (I.links_iff _ _ _).mp (I.links_sub
    (sub_cup (sub_trans hb (inl_sub _ _)) (sub_trans he (inr_sub _ _)))
    (h.post_paid.valid.path h1 h2)) X hx

end Focus
end ConstrainedForest.Instance.Site
