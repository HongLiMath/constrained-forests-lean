import InitialNumbers
/-! Errors at the initial mergers, on the same focused strip, with
the same incumbent and the checks generated from the actual hierarchy. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site.Focus
open TrailSystem Kruskal Strata
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch}
    {cut : I.PinCut} {r : Off.SplitOne} {M : Engine I}
    (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader r)
include h hm hs

theorem initial_bounds (hi : w.Listed v b) (ht : (w.trails v cut r).Ready M)
    (hy : I.Tested w.y ((w.trails v cut r).conflictPass (w.nowD v) M
      ((w.trails v cut r).book (w.nowD v)))) :
    (w.trails v cut r).InitialBounds (w.nowD v) M w (w.W v cut)
      (w.pre v) (w.incumbent v b) (w.Tpart v) := by
  let H := w.trails v cut r
  let d := w.nowD v
  have a := h.arena hm hs ht
  have hx := h.post_bounds hm hs hi
  have h0 : H.r₀ ≤ 2+12*lambdaCF := Rat.le_trans (h.trails_upper hs cut) (h.scaled_cap hm)
  have ho : H.overhead w ≤ 12*lambdaCF :=
    Rat.le_trans (h.tether hm hs).2.1 (h.tether hm hs).2.2
  have hl := h.loss_bounds hm hs
  have ht' := h.toGood.time_part_nonneg v
  obtain ⟨hp,hL,ha⟩ := initial_charge_arith (Rat.le_trans hl.1 hl.2.2.1) hx.nonneg
    (root_bounds h.post_nn).1 (gap_nonneg _ _) (gap_nonneg _ _) ht' hx.small
  have hb := a.placed.value_range a.placed.coarse
  obtain ⟨hc,he,hw⟩ := rounded_base_arith hx.posW lC_pos lC_small gamma_to_lC
    hL hb.1 hb.2 (base_bounds a.placed.coarse).2
  refine ⟨a.placed.initial,hx.posW,hx.nonneg,ht',hw,hc,a.placed.root_error ht h0,
    Rat.le_trans (a.placed.buffer_units a.placed.coarse) (h.buffers hm hs hi),?_⟩
  intro o
  have hcost : H.massCost = w.W v cut := h.trails_cost hs cut
  have pos : 0 < H.massCost := by rw [hcost]; exact hx.posW
  have hp' : root H.P d ≤ gammaCF^90*H.massCost := by rw [hcost]; exact hp
  have hc' : gap (base (H.book d)) H.massCost ≤ 8*lambdaC*H.massCost := by rw [hcost]; exact hc
  have he' : 2*base (H.book d) ≤ 3*H.massCost := by rw [hcost]; exact he
  have ha' : H.residue d H.massCost (w.pre v) (w.incumbent v b) (w.Tpart v) ≤
      gammaCF^90*H.massCost := by rw [hcost]; exact ha
  have hz := a.combined_error pos (h.Dstar_bound hm hs hi) h0 ho hp' hc' he' ha' hy o
  rw [h.trails_cost hs cut] at hz
  exact hz

end ConstrainedForest.Instance.Site.Focus
#print axioms ConstrainedForest.Instance.Site.Focus.initial_bounds
