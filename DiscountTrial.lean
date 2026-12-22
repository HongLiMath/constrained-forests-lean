import ActualSavings
/-! The discounted forest is explicitly purchased and tested against the incumbent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open Off Kruskal BSet Strata TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {m : Branch I.n → Law (Draw I)} {L : Book I.n} {rule : Branch I.n → Prop}

namespace TrailSystem.Offers
variable (o : H.Offers d M L m) (ht : Layout (ZeroOn (H.coarseBott d)) rule H.P L)
include o ht
theorem roads (hf : H.TrailBound d) :
    H.realizable d M (H.discounted d L m) := by
  apply (o.selected ht.unique).actual hf
  intro q hq
  exact ⟨(ht.member _ hq).1,(ht.member _ hq).2.1⟩

theorem feasible (hz : I.f H.P = false) (X : I.Cut) (hu : Uncut (H.discounted d L m) X)
    (hf : FlatTips (I:=I) (H.coarseBott d) H.P X) : I.f (cap H.P X) = false :=
  layout_feasible ht (fun _ hq => (o.selected ht.unique).detach hq (ht.member _ hq).2.1) hu hf hz
end TrailSystem.Offers

namespace Site
def discountTrial (w : I.Site) (v : I.Vertex) (M : Engine I) (cut : I.PinCut) (r : SplitOne)
    (L : Book I.n) (m : Branch I.n → Law (Draw I)) :=
  w.offerLinks v M ((w.trails v cut r).discounted (w.nowD v) L m)

theorem Focus.discount_bound {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut}
    {r : SplitOne} (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Off.Mader r)
    (o : (w.trails v cut r).Offers (w.nowD v) M L m)
    (ht : Layout (ZeroOn ((w.trails v cut r).coarseBott (w.nowD v))) rule (w.localTerm v) L)
    (hi : w.discountTrial v M cut r L m ∈ b.trials) :
    w.incumbent v b ≤ w.pre v + rs ((w.trails v cut r).discounted (w.nowD v) L m)
      (Link.length (w.trails v cut r) (w.nowD v)) :=
  h.compare_links (o.roads ht (h.trail_bound hm hs)) (o.feasible ht (h.toGood.trace_zero v)) hi
end Site
end ConstrainedForest.Instance

#print axioms ConstrainedForest.Instance.Site.Focus.discount_bound
