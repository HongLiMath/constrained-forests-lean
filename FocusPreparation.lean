import BuildPreparation
/-! Deduce the full preparation certificate from membership in the actual batch. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open Off Kruskal Strata TrailSystem
variable {I : Instance} (w : I.Site) (v : I.Vertex) (M : Engine I)
    (cut : I.PinCut) (r : SplitOne) (D : PairSolver I) (N : Decomposer (Link I))

variable {w v M cut r D N} {b : I.Batch}

namespace Focus
variable (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Mader r)
    (ht : (w.trails v cut r).Ready M) (u : w.IncludesPrep v M cut r D N b)
include h hm hs ht u

theorem initial :
    (w.trails v cut r).InitialBounds (w.nowD v) M w (w.W v cut)
      (w.pre v) (w.incumbent v b) (w.Tpart v) :=
  h.initial_bounds hm hs u.listed ht
    ((u.tests h).sub fun _ he => List.mem_append.mpr (.inl he))

theorem preparation (hn : ConvexRecovery N) (hd : Matching.Edmonds D) :
    let H := w.trails v cut r
    let d := w.nowD v
    H.Prepared d M (H.preparedBook d M D N) (H.ordinaryFlag d M D N) (w.W v cut) := by
  let H := w.trails v cut r
  let d := w.nowD v
  have g := h.arena hm hs ht
  have hi := h.initial hm hs ht u
  have hf : I.Tested w.y (H.firstRows d M) :=
    (u.tests h).sub fun _ he => List.mem_append.mpr (.inr (List.mem_append.mpr (.inl he)))
  have hy : ∀ j, j < 48 → I.Tested w.y (H.roundRows d M D N j) :=
    fun j hj => (u.tests h).sub fun _ he => List.mem_append.mpr (.inr (List.mem_append.mpr
      (.inr (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,he⟩))))
  refine g.prepared hi hf hn hd hy (h.large_comparison hm hs ht hd u.large) ?_ ?_
  · exact h.discount_bound hm hs (g.first_rates hi hf hn).offers
      (g.placed.first_trial ht).regional_layout u.first
  · intro j hj
    have z : H.SecondRound d M (H.mixed d M D N) (H.secondActive d M N) N j w
        (w.W v cut) (w.pre v) (w.incumbent v b) :=
      ⟨g,g.small_start hi hf hn hd,g.mixed_input hi hf hn hd,hj,hy _ hj,hn⟩
    exact h.discount_bound hm hs z.rates.offers z.pass.regional_layout (u.stable hj)

#print axioms preparation

end Focus
end ConstrainedForest.Instance.Site
