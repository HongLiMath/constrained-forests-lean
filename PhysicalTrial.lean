import RoadForest
/-! A feasible, priced strip candidate from an actual list of links.
Each trail is replaced by an available road of no larger cost. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open Off Kruskal BSet Strata TrailSystem
variable {I : Instance} (w : I.Site) (v : I.Vertex) (M : Engine I) (xs : List (Link I))
def offerLinks := (w.space v).roadForest (w.post v) M xs
def largeTrial (cut : I.PinCut) (r : SplitOne) (N : PairSolver I) :=
  w.offerLinks v M ((w.trails v cut r).largeLinks (w.nowD v) M N)

namespace Focus
variable {w v M xs} {b : I.Batch} {cut : I.PinCut} {r : SplitOne} {N : PairSolver I}
    (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader r)
theorem terminal_trace (X : I.Cut) :
    I.f (cap (w.strip v) X) = I.f (cap (w.localTerm v) X) := by
  apply I.proper.trace_congr
  intro u hu
  have he : w.strip v u = w.localTerm v u := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hv => (I.trace_in _ _).mpr ⟨hv,hu⟩,fun hv => ((I.trace_in _ _).mp hv).1⟩
  rw [cap,cap,he]

include h hm hs
theorem trail_bound : (w.trails v cut r).TrailBound (w.nowD v) := by
  intro p hp a c ha hc h1 h2
  have ht := (w.trails_spec v cut hs).2.traces p hp
  obtain ⟨A,hA,hl,hd⟩ := I.trail_cheap h.toGood.normal ht ha hc
  have hh := h.post_paid.valid
  exact hh.cheap (hh.included _ h1) (hh.included _ h2)
    ⟨A,sub_trans hA (I.internal_edges_sub (w.core_spec hm v).inside _),hl,hd⟩

omit hm hs in
theorem compare_links (hr : (w.trails v cut r).realizable (w.nowD v) M xs)
    (hf : ∀ X, Uncut xs X →
      FlatTips (I:=I) ((w.trails v cut r).coarseBott (w.nowD v)) (w.localTerm v) X →
      I.f (cap (w.localTerm v) X) = false)
    (hi : w.offerLinks v M xs ∈ b.trials) :
    w.incumbent v b ≤ w.pre v + rs xs (Link.length (w.trails v cut r) (w.nowD v)) := by
  have hp := h.post_paid
  have he : (w.trails v cut r).P = (w.space v).P := rfl
  apply Rat.le_trans (h.actual_comparison hi _ (hp.forest_allowed he hr)) (hp.forest_cost he hr)
  intro X hx
  obtain ⟨hu,hz⟩ := hp.forest_cut he hr hx
  rw [terminal_trace (w:=w) (v:=v) X]
  exact hf X hu hz

theorem large_comparison (ht : (w.trails v cut r).Ready M) (hn : Matching.Edmonds N)
    (hi : w.largeTrial v M cut r N ∈ b.trials) :
    let H := w.trails v cut r
    w.incumbent v b ≤ w.pre v + rs (H.largeLinks (w.nowD v) M N) (Link.length H (w.nowD v)) := by
  have hp := h.priced hm hs
  have hh := (h.arena hm hs ht).placed
  exact h.compare_links ((hh.selection_ok ht hn).realizable hp (h.trail_bound hm hs))
    (fun _ hu hz => hh.large_feasible ht hn (h.toGood.trace_zero v) hu hz) hi
end Focus
end ConstrainedForest.Instance.Site
