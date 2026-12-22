import TwoGrowth
/-! Expand a comparison graph in the actual strip. No feasibility test for the comparison graph is needed. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.Site
open Off Kruskal BSet Strata TrailSystem FG
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch} {M : Engine I}
    {cut : I.PinCut} {r : SplitOne} {D : PairSolver I} {N : Decomposer (Link I)}
    {E₀ : CircuitFinder} {L : Book I.n} {a : I.Cut → Bool} {S : Choice I}
    {j : Nat} {x z : I.Vertex} {G : Graph I.Vertex}

namespace Focus
variable (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader r)
    (ht : (w.trails v cut r).Ready M) (hn : ConvexRecovery N) (hd : Matching.Edmonds D)
    (ha : Rect.Asinowski) (he : Hierholzer E₀)
include h

theorem growth_roads (M : Engine I) (hg : Supported (verts (w.localTerm v)) G)
    (hx : x ∈ verts (w.localTerm v)) (hz : z ∈ verts (w.localTerm v))
    (hf : ∀ X, Stable G X → X x=X z → (w.trails v cut r).need X=false) :
    w.Ypart v≤w.pre v+rs G ((w.trails v cut r).roadFee (w.nowD v))+2*w.Tpart v := by
  let H := w.trails v cut r
  let J := w.offerGraph v M cut r G
  have hp := h.post_paid
  have he : H.P=(w.space v).P := rfl
  have hl := H.direct_ok hg (w.nowD v) M
  have hF : sub J w.M := sub_trans (hp.forest_allowed he hl) (w.available_sub v)
  have hj : w.G.TwoCover (w.strip v) J x z := by
    intro X hX hm hs
    obtain ⟨hu,hz⟩ := hp.forest_cut he hl hm
    have hh := hf _ (direct_stable hg hu hz) hs
    change H.need X=false at hh
    have ht : I.f H.P=false := h.toGood.trace_zero v
    rw [need,ht,if_neg (by decide)] at hh
    change I.f (cap w.U X)=false
    rw [cap_eq_of_sub (sub_trans hX (w.strip_sub v)),←cap_eq_of_sub hX,
      terminal_trace (w:=w) (v:=v) X]
    exact hh
  have ht := hj.growth h.toGood.growing hF (h.toGood.stable_strip v)
    (w.local_term_mem (mem_verts.mp hx)) (w.local_term_mem (mem_verts.mp hz))
  apply Rat.le_trans ht
  apply Rat.add_le_add_right.mpr
  rw [←bill_edges]
  exact hp.forest_cost he hl

include hm hs ht in
theorem after_removal
    (t : (w.trails v cut r).FixedTree (w.nowD v) M L a (w.W v cut) (w.pre v) (w.incumbent v b) S)
    (hi : (w.trails v cut r).InitialBounds (w.nowD v) M w (w.W v cut) (w.pre v)
      (w.incumbent v b) (w.Tpart v))
    (hy : I.Tested w.y ((w.trails v cut r).inkRows (w.nowD v) M)) (j : Nat) :
    let H := w.trails v cut r
    let d := w.nowD v
    w.Ypart v≤H.escapeCost d M L a j S + 100*μ*w.W v cut+2*w.Tpart v := by
  obtain ⟨x,hx,z,hz,hf⟩ := t.sampled.remnant_demands (h.arena hm hs ht) hi hy j
  have hp := h.growth_roads M (t.sampled.remnant_inside j) hx hz hf
  have hu := t.sampled.remnant_bill h.post_nn (h.trail_bound hm hs) j
  exact (show ∀ y c a b e x w : Rat, y≤c+a+2*b → a≤e+x → x+c≤w →
    y≤e+w+2*b by intros;grind) _ _ _ _ _ _ _ hp hu t.extra_le

end Focus
end ConstrainedForest.Instance.Site
