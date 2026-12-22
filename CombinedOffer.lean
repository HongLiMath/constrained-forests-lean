import PhysicalOffers
/-! Testing the union of direct terminal edges and supplementary physical roads against the incumbent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open BSet Kruskal Off Strata FG TrailSystem TrailSystem.Trades
variable {I : Instance} (w : I.Site) (v : I.Vertex) (M : Engine I) (cut : I.PinCut)
    (r : SplitOne) (G T : Graph I.Vertex)

namespace Focus
variable {w v M cut r G T} {b : I.Batch}
    (h : w.Focus v b) (hm : I.MinPins w.y cut)
include h hm

theorem assessed (he : w.offerBoth v M cut r G T ∈ b.trials) :
    Assessed (w.trails v cut r) (w.nowD v) (w.pre v) (w.incumbent v b) G T := by
  intro hg ht hf
  let H := w.trails v cut r
  have hd : H.realizable (w.nowD v) M (H.directLinks (w.nowD v) G) := H.direct_ok hg _ _
  have hp := h.post_paid
  have hh : H.P=(w.space v).P := rfl
  apply Rat.le_trans (h.actual_comparison he _ (sub_cup (hp.forest_allowed hh hd) (h.ray_allowed hm ht)))
  · apply Rat.le_trans (I.cost_union _ _)
    rw [←bill_edges]
    exact price_add (hp.forest_cost hh hd) (h.ray_cost hm ht)
  intro X hx
  have hx' : I.misses (w.offerGraph v M cut r G) X := fun _ h' => hx _ (inl_sub _ _ _ h')
  obtain ⟨hu,hz⟩ := hp.forest_cut hh hd hx'
  have h0 : I.f H.P=false := h.toGood.trace_zero v
  have h1 : H.need X=false :=
    hf _ (direct_stable hg hu hz) (h.ray_cut hm ht hx)
  rw [need,h0,if_neg (by decide)] at h1
  rw [terminal_trace (w:=w) (v:=v) X]
  exact h1
#print axioms assessed

end Focus
end ConstrainedForest.Instance.Site
