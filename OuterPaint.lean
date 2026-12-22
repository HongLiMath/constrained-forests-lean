import SourcePaint
/-! No price is necessary for sources outside the support block or for a binary source with a monochromatic child. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG
namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

omit t h in
theorem hue_back (hs : ∀ i, sub (X i) A) (hx : A x=false) : hue X x=none := by
  apply List.find?_eq_none.mpr
  intro i _ hh
  exact Bool.noConfusion (hx.symm.trans (hs i x hh))

theorem paint_outside (ha : IsBlock H.P (H.sourceBook L a) A) (hs : ∀ i, sub (X i) A)
    (hq : q ∈ H.sourceBook L a) (hn : ¬ sub q.top A) :
    H.sourcePaint d M L a X q ≤ 0 := by
  apply t.prepared.paint_uniform h (c:=none)
  intro x z he
  cases hx : A x with
  | false => exact .inl (hue_back hs hx)
  | true =>
    have hz : A z=false := Bool.eq_false_iff.mpr (fun hh =>
      hn (t.joined.block_owner ha hq he hx hh))
    exact .inr (hue_back hs hz)

theorem paint_support (ha : IsBlock H.P (H.sourceBook L a) A) (hs : ∀ i, sub (X i) A) :
    H.paintTotal d M X ≤ H.blockPaint d M L a X A :=
  t.prepared.paint_sub h fun _ hq hn => t.paint_outside h ha hs hq hn

theorem paint_child (hq : q ∈ H.ordList L a) (ha : A ∈ q.kids)
    (hc : ∀ x, A x=true → hue X x=c) : H.sourcePaint d M L a X q ≤ 0 := by
  apply t.prepared.paint_uniform h (c:=c)
  intro x z he
  have hp : A x≠A z := binary_port (t.ord_legal hq) (t.ord_len hq) ha he
  cases hx : A x with
  | true => exact .inl (hc _ hx)
  | false => exact .inr (hc _ (by cases hz : A z <;> grind))

theorem mixed_child (hq : q ∈ H.ordList L a) (ha : A ∈ q.kids)
    (hp : 0 < H.sourcePaint d M L a X q) :
    ∃ x z, A x=true ∧ A z=true ∧ hue X x≠hue X z := by
  obtain ⟨z,hz⟩ := (t.ord_legal hq).live _ ha
  apply Classical.byContradiction
  intro hn
  exact Rat.not_lt.mpr (t.paint_child h hq ha (c:=hue X z) (fun x hx =>
    Classical.byContradiction fun he => hn ⟨x,z,hx,hz,he⟩)) hp

end Sampled
end ConstrainedForest.Instance.TrailSystem
