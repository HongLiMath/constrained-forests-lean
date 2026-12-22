import CoveredPaint
/-! Describe a coloring by the ordinary edges on whose deletion it becomes constant. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

structure Drawn (A : I.Cut) (Q : Book I.n) : Prop where
  owned : ∀ q ∈ Q, q ∈ H.ordList L a ∧ sub q.top A
  trace : ∀ i x y, A x=true → A y=true → X i x≠X i y →
    ∃ q ∈ Q, H.splitLabel d M L a S q x≠H.splitLabel d M L a S q y

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG
namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

omit t h in
theorem hue_witness (hw : H.Drawn d M L a S X A Q)
    (hx : A x=true) (hz : A z=true) (he : hue X x≠hue X z) :
    ∃ q ∈ Q, H.splitLabel d M L a S q x≠H.splitLabel d M L a S q z := by
  by_cases hc : ∀ i, X i x=X i z
  · exact False.elim (he (congrArg (List.find? · (List.finRange 2)) (funext hc)))
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hc
  exact hw.trace i x z hx hz hi

omit h in
theorem color_witness (hw : H.Drawn d M L a S X A Q)
    (hb : IsBlock H.P (H.sourceBook L a) B) (hs : sub B A)
    (hx : B x=true) (hz : B z=true) (he : hue X x≠hue X z) :
    ∃ q ∈ Q, sub q.top B ∧ H.splitLabel d M L a S q x≠H.splitLabel d M L a S q z := by
  obtain ⟨q,hq,hk⟩ := hue_witness hw (hs _ hx) (hs _ hz) he
  refine ⟨q,hq,?_,hk⟩
  exact Classical.byContradiction fun hn => hk
    (t.away_constant (hw.owned _ hq).1 hb hn _ (mem_verts.mpr hx) _ (mem_verts.mpr hz))

theorem costly_child (hw : H.Drawn d M L a S X A Q) (hr : r ∈ H.ordList L a)
    (hs : sub r.top A) (hp : 0 < H.sourcePaint d M L a X r) (hb : B ∈ r.kids) :
    ∃ q ∈ Q, sub q.top B := by
  obtain ⟨x,z,hx,hz,he⟩ := t.mixed_child h hr hb hp
  obtain ⟨q,hq,hsub,_⟩ := t.color_witness hw (.inr ⟨_,(ordinary_iff.mp hr).1,hb⟩)
    (sub_trans ((t.ord_legal hr).below _ hb) hs) hx hz he
  exact ⟨q,hq,hsub⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem
