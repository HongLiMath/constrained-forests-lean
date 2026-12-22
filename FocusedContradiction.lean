import ComparisonRoads
/-! The surviving graph bounds growth strictly below the positive strip contribution. This rules out failure of the local guarantee. -/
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
include h hm hs ht hn ha he

omit h hm hs ht hn ha he in
theorem growth_contradiction {Y W P T E m l : Rat}
    (hl : 11000*l≤1) (hm : 1000000*m≤1)
    (hy : 0<Y) (hw : 0<W) (hp : 0≤P) (ht : P+T≤100*l*Y)
    (hc : W≤(2+110*l)*Y) (he : E<(44/100)*W)
    (hg : Y≤E+100*m*W+2*T) : False := by
  have hl' := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt hy)
  have hm' := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt hw)
  have he' : 100*E<44*W := by
    have hx := Rat.mul_lt_mul_of_pos_left he (by decide +kernel : (0:Rat)<100)
    rwa [←Rat.mul_assoc,show (100:Rat)*(44/100)=44 by decide +kernel] at hx
  grind

theorem no_focus
    (hi : (w.trails v cut r).InitialBounds (w.nowD v) M w (w.W v cut) (w.pre v)
      (w.incumbent v b) (w.Tpart v)) (hu : w.Listed v b)
    (g : (w.trails v cut r).Prepared (w.nowD v) M L a (w.W v cut))
    (hc : let H := w.trails v cut r
          let d := w.nowD v
          H.BaseComparisons d M L a N (H.chooseTree d M L a N) (w.pre v) (w.incumbent v b) E₀)
    (hx : let H := w.trails v cut r
          let d := w.nowD v
          H.ExchangeChecks d M L a (H.chooseTree d M L a N) w (w.pre v) (w.incumbent v b))
    (hy : I.Tested w.y ((w.trails v cut r).inkRows (w.nowD v) M)) : False := by
  have ha' := h.arena hm hs ht
  have hf := h.trail_bound hm hs
  have t := g.fixed_tree ha' hi hn hf hc.free
  obtain ⟨j,_,he'⟩ := t.escape ha' hi hy hn ha he (h.trails_cost hs cut)
    (h.Dstar_bound hm hs hu) hf hc hx
  exact growth_contradiction lambda_small (by decide +kernel : 1000000*μ≤1) h.growth
    hi.positive (h.toGood.max_nonneg v) h.bounds.2.2.1 (h.scaled_price hm) he'
    (h.after_removal hm hs ht t hi hy j)

end Focus
end ConstrainedForest.Instance.Site
