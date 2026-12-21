import Extension
/-! The minimum extension keeps a connected positive support. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open BSet
variable {I : Instance} (w : I.Site)
def core (v : I.Vertex) (cut : I.PinCut) := I.extension w.y cut (w.localTerm v) (w.strip v)

theorem local_subset (v : I.Vertex) : sub (w.localTerm v) (w.strip v) :=
  fun _ hu => ((I.trace_in _ _).mp hu).1

theorem local_P (v : I.Vertex) : sub (w.localTerm v) w.P := by
  intro u hu
  obtain ⟨h1,h2⟩ := (I.trace_in _ _).mp hu
  exact (I.trace_in _ _).mpr ⟨w.strip_sub v _ h1,h2⟩

theorem core_spec {cut : I.PinCut} (hm : I.MinPins w.y cut) (v : I.Vertex) :
    I.MinExtension w.y (w.localTerm v) (w.strip v) (w.core v cut) :=
  I.extension_spec hm (w.local_subset v)

namespace Focus
variable {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut}
  (h : w.Focus v b) (hm : I.MinPins w.y cut)
include h
theorem pair : ∃ a c, w.localTerm v a = true ∧ w.localTerm v c = true ∧ a ≠ c := by
  obtain ⟨u,hu,ha⟩ := w.zones.onto_iff.mp h.occupied
  have ht : I.terminalsIn (w.strip v) u = true := (I.trace_in _ _).mpr
    ⟨w.strip_iff.mpr ⟨h.toNarrow.retained u hu,ha⟩,((I.trace_in _ _).mp hu).2⟩
  obtain ⟨c,hc,hc'⟩ := I.live_pair (h.toNarrow.strip_zero v) ht
  exact ⟨u,c,ht,hc',hc⟩

include hm
theorem core_cap : I.capY w.y (w.core v cut) ≤ 2+7*lambdaCF :=
  Rat.le_trans ((w.core_spec hm v).minimum _ (w.local_subset _) (sub_refl _))
    (h.toNarrow.strip_cap h.occupied)

theorem core_split {X : I.Cut} (hs : w.StripSplit v X) :
    thresholdCF ≤ I.capY w.y (cap (w.core v cut) X) := by
  obtain ⟨⟨a,ha,hx⟩,c,hc,hy⟩ := hs
  have hk := w.core_spec hm v
  exact w.lower_terminal_cut h.toGood
    (sub_trans (cap_left _ _) (sub_trans hk.inside (w.strip_sub v)))
    ⟨⟨a,w.local_P v _ ha,by simp [cap,hk.contains a ha,hx]⟩,
      c,w.local_P v _ hc,by simp [cap,hy]⟩

theorem core_internal {X : I.Cut} (hs : w.StripSplit v X) :
    0 < I.pCut (w.core v cut) w.y X := by
  have h1 := h.core_split hm hs
  obtain ⟨⟨a,ha,hx⟩,c,hc,hy⟩ := hs
  have h2 := h.core_split hm (X:=compl X)
    ⟨⟨c,hc,by simp [compl,hy]⟩,a,ha,by simp [compl,hx]⟩
  change thresholdCF ≤ I.capY w.y (diff (w.core v cut) X) at h2
  rw [I.cut_partition] at h1
  rw [I.other_partition] at h2
  exact lt_le (margin_arith lambda_small (h.core_cap hm)).1 (sep_margin h1 h2)

theorem connected_core {a : I.Vertex} (ha : w.localTerm v a = true) :
    I.keepAt (w.core v cut) w.y a = w.core v cut := by
  have hk := w.core_spec hm v
  have hn := hk.contains _ ha
  refine (hk.minimal _ ?_ (I.keep_subset hn _) (I.keep_cheaper h.toGood.nonneg hn)).symm
  intro c hc
  exact I.p_connects (a:=a) (b:=c) h.toGood.nonneg
    (fun _ hx hy => h.core_internal hm ⟨⟨c,hc,hx⟩,a,ha,hy⟩)

end Focus
end ConstrainedForest.Instance.Site
