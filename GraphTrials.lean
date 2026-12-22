import SamplePrices
import FocusPreparation
/-! Test a priced terminal graph by the roads of its positive-price edges. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open Kruskal Off Strata BSet FG
variable {I : Instance} (H : I.TrailSystem)

namespace TrailSystem
def need (X : I.Cut) := if I.f H.P then false else I.f (cap H.P X)
theorem need_local : LocalDemand (verts H.P) H.need := by
  cases he : I.f H.P with
  | false =>
    have hh := LocalDemand.restrict (V:=verts H.P) I.proper he (fun _ hx => mem_verts.mpr hx)
    unfold need
    simp only [he,Bool.false_eq_true,if_false]
    exact hh
  | true =>
    unfold need
    simp only [he,if_true]
    exact ⟨⟨rfl,fun _ => rfl,fun _ _ _ => rfl⟩,fun _ _ _ => rfl⟩
end TrailSystem

namespace Site
open TrailSystem
variable (w : I.Site) (v : I.Vertex) (M : Engine I)
  (cut : I.PinCut) (r : SplitOne) (G : Graph I.Vertex)

def offerGraph := w.offerLinks v M ((w.trails v cut r).directLinks (w.nowD v) G)

namespace Focus
variable {w v M cut r G} {b : I.Batch}
    (h : w.Focus v b)
include h
theorem compare_graph (hs : Supported (verts (w.localTerm v)) G)
    (hf : ∀ X, Stable G X → (w.trails v cut r).need X=false)
    (hm : w.offerGraph v M cut r G ∈ b.trials) :
    w.incumbent v b ≤ w.pre v + rs G ((w.trails v cut r).roadFee (w.nowD v)) := by
  let H := w.trails v cut r
  have hz : I.f H.P=false := h.toGood.trace_zero v
  rw [← bill_edges]
  apply h.compare_links (H.direct_ok hs _ _) _ hm
  intro X hx hh
  have hh' := hf X (direct_stable hs hx hh)
  change H.need X=false at hh'
  rw [need,hz,if_neg (by decide)] at hh'
  exact hh'

theorem tree_trial {L : Book I.n} {a : I.Cut → Bool} {S : Choice I} {W : Rat}
    (t : (w.trails v cut r).Sampled (w.nowD v) M L a W S)
    (hf : (w.trails v cut r).TrailBound (w.nowD v))
    (hm : w.offerGraph v M cut r ((w.trails v cut r).sampleTree (w.nowD v) M L a S) ∈ b.trials) :
    w.incumbent v b ≤ w.pre v + (w.trails v cut r).sampleBill (w.nowD v) L a S := by
  let H := w.trails v cut r
  have he := h.compare_graph t.tree.support
    (fun _ hx => H.need_local.zero (t.tree.connected _ hx)) hm
  exact Rat.le_trans he (Rat.add_le_add_left.mpr
    (Rat.le_trans (rs_mono (fun _ _ => H.cheap_road _ _)) (t.tree_bound hf)))

#print axioms tree_trial
end Focus
end Site
end ConstrainedForest.Instance
