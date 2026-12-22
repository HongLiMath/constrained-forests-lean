import TreePainting
/-! A missed endpoint is separated from the chosen color by a lower cut. The entire path crosses that cut. -/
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
include t

theorem miss_left (hw : H.Drawn d M L a S X A Q) (hr : r ∈ H.ordList L a)
    (hs : sub r.top A) (hb : B ∈ r.kids) (hy : B (repEdge M S r).1=true)
    (hx : B x=true) (hz : r.top z=true) (hn : B z=false)
    (he : hue X x≠hue X (repEdge M S r).1) :
    ∃ q ∈ Q, r ≠ q ∧ H.splitLabel d M L a S q x≠H.splitLabel d M L a S q z := by
  have hm := (ordinary_iff.mp hr).1
  obtain ⟨q,hq,hsub,hneq⟩ := t.color_witness hw (.inr ⟨_,hm,hb⟩)
    (sub_trans ((t.ord_legal hr).below _ hb) hs) hx hy he
  exact ⟨q,hq,t.unequal_parent hm hb hsub,
    fun hh => hneq (hh.trans (t.sibling_color (hw.owned _ hq).1 hr hb hsub hz hn))⟩

theorem miss_witness (hw : H.Drawn d M L a S X A Q) (hr : r ∈ H.ordList L a)
    (hs : sub r.top A) (ho : r.owns (some x) (some z)=true)
    (he : hue X x≠hue X (repEdge M S r).1) (hf : hue X z≠hue X (repEdge M S r).1) :
    ∃ q ∈ Q, r ≠ q ∧ H.splitLabel d M L a S q x≠H.splitLabel d M L a S q z := by
  have hl := t.ord_legal hr
  obtain ⟨B,hb,hy⟩ := hl.covers _ (t.rep_nodes hr).1
  have hh : B x≠B z := binary_port hl (t.ord_len hr) hb ho
  have ht : r.top x=true ∧ r.top z=true :=
    (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ho).1
  cases hx : B x with
  | true => exact t.miss_left hw hr hs hb hy hx ht.2 (Bool.eq_false_iff.mpr
      (fun hz => hh (hx.trans hz.symm))) he
  | false =>
    obtain ⟨q,hq,hne,he'⟩ := t.miss_left hw hr hs hb hy
      (show B z=true by cases hz : B z <;> grind) ht.1 hx hf
    exact ⟨q,hq,hne,Ne.symm he'⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem
