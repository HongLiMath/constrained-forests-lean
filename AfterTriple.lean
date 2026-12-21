import TripleBounds
import DistinctSites
/-! The conclusions of the star-buying phase for the same incumbent
that will be compared with the later candidates. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open Kruskal
variable {I : Instance} (w : I.Site)
def post (v : I.Vertex) := (w.space v).finalShop
def nowD (v : I.Vertex) := (w.post v).C.d
def Lstar (v : I.Vertex) := mst (w.localTerm v) (w.nowD v)
def peakStar (v : I.Vertex) := root (w.localTerm v) (w.nowD v)
def pre (v : I.Vertex) := (w.post v).pre
def Listed (v : I.Vertex) (b : I.Batch) : Prop :=
  ∀ F ∈ (w.space v).tests, F ∈ b.trials

structure PostBounds (v : I.Vertex) (b : I.Batch) (cut : I.PinCut) (s : Off.SplitOne) : Prop where
  posW : 0 < w.W v cut
  large : (2-101*lambdaCF)*w.Ypart v ≤ w.W v cut
  posL : 0 < w.Lstar v
  split : ∃ a c, w.localTerm v a = true ∧ w.localTerm v c = true ∧
    0 < bott (w.localTerm v) (w.nowD v) a c ∧ 0 < w.nowD v a c
  saving : gammaCF*(w.L v-w.Lstar v) ≤ w.L v - w.incumbent v b
  paid : w.pre v ≤ w.L v - w.Lstar v
  nonneg : 0 ≤ w.pre v
  peak : w.peakStar v ≤ w.peak v
  loss : let H := w.trails v cut s
    2*H.endLoss (w.nowD v) + H.gaps (w.nowD v) id ≤ 2*H.Dstar (w.nowD v)
  small : let W' := w.W v cut
    (w.trails v cut s).Dstar (w.nowD v) + w.pre v + w.peakStar v +
    gap W' (w.incumbent v b) + gap W' (w.Lstar v) + w.Tpart v ≤ gammaCF^90*W'

namespace Focus
variable {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {s : Off.SplitOne}
  (h : w.Focus v b)
include h
theorem post_paid : (w.space v).Paid (w.post v) := ((w.space v).final_spec h.space_ok).1
theorem post_settled : (w.space v).Settled (w.post v).C :=
  ((w.space v).final_spec h.space_ok).2.1
theorem post_nn : Nonneg (w.localTerm v) (w.nowD v) := h.post_paid.valid.term_nn

theorem post_bounds (hm : I.MinPins w.y cut) (hs : Off.Mader s) (hi : w.Listed v b) :
    w.PostBounds v b cut s := by
  obtain ⟨hq,_,hf,hl,_⟩ := (w.space v).final_spec h.space_ok
  have ht := h.before hm hs (hi _ hf)
  have h0 : 0 ≤ w.pre v := Rat.le_trans (I.cost_nonneg _) hq.billed
  have hf' : w.incumbent v b ≤ w.pre v + w.Lstar v :=
    Rat.le_trans (h.tree_test hq.allowed hq.valid (hi _ hl)) (Rat.add_le_add_right.mpr hq.billed)
  have hp := (root_bounds h.post_nn).1
  have hr := Rat.le_trans (h.trails_upper hs cut) (h.scaled_cap hm)
  obtain ⟨h1,h2,h3,h4⟩ := overall_small ht lambda_pos lambda_small gamma_pos gamma_small
    small_gamma_ratio.1 h.growth (h.toGood.time_part_nonneg v) hr hp hq.peak h0 hq.discount hf'
  refine ⟨ht.positive,ht.large,h1,two_sites h.post_nn h1,h3,h2,h0,hq.peak,
    (w.trails v cut s).d_pay (h.protected_trails hm hs) h.post_nn,?_⟩
  dsimp only
  unfold TrailSystem.Dstar
  rw [h.trails_cost hs cut]
  exact Rat.le_trans h4
    (Rat.mul_le_mul_of_nonneg_right small_gamma_ratio.2 (Rat.le_of_lt ht.positive))

theorem loss_bounds (hm : I.MinPins w.y cut) (hs : Off.Mader s) :
    let H := w.trails v cut s
    let d := w.nowD v
    0 ≤ H.endLoss d ∧ 0 ≤ H.gaps d id ∧ H.endLoss d ≤ H.Dstar d ∧ H.gaps d id ≤ 2*H.Dstar d :=
  (w.trails v cut s).paid_bounds (h.protected_trails hm hs) h.post_nn
    (fun _ hp => (h.path_bounds hm hs h.post_paid.valid hp).2)

end Focus
end ConstrainedForest.Instance.Site
#print axioms ConstrainedForest.Instance.Site.Focus.post_bounds
