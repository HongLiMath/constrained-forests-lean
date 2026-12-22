import SideClosure
/-! Every retained border either separates the fine sides, or contains both in full. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def HoldsSides (k : Key I) (A : I.Cut) :=
  ∀ (b : Bool) (x z : I.Vertex), H.fineSide d k b x=true → H.fineSide d k (!b) z=true →
    A x=true → A z=true → sub (H.fineSide d k b) A

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {k : Key I} {x z y' : I.Vertex} {b : Bool} {p : Trail I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Priced d) (hk : k ∈ H.groups d)
include g h hk

theorem regular_closed_sides (hq : q ∈ L) (ha : a q.top=true)
    (he : A=q.top ∨ A ∈ q.kids) : H.HoldsSides d k A := by
  intro b x z hx hz hA hB y hy
  have hv := g.history
  have hl := (hv.member _ hq).2.1
  have hs : sub A q.top := he.elim (fun h => h.symm ▸ sub_refl _) (hl.below _)
  have hh := h.regular_carry hk hv hq (g.ordinary.regular _ hq ha) hx hz
    (hs _ hA) (hs _ hB) hy
  have ht := (side_iff.mp hy).1
  rcases he with he|he
  · obtain ⟨C,hc,hx'⟩ := hl.covers x (hs _ hA)
    rw [he]
    exact hl.below _ hc y (child_global hv _ hq C hc x y hx' ht hh)
  · exact child_global hv _ hq A he x y hA ht hh

theorem border_sides (hb : border H.P L (sourceFlag L a) A=true) :
    H.HoldsSides d k A := by
  rcases border_iff.mp hb with he|he|⟨q,hq,ha,ht⟩
  · subst A
    exact fun b _ _ _ _ _ _ => H.side_sub d k b
  · obtain ⟨q,hq,ha,r,hr,ht⟩ := later_iff.mp he
    have hrq := List.mem_singleton.mp hr
    subst r
    exact g.regular_closed_sides h hk hq ha (.inl ht.symm)
  · exact g.regular_closed_sides h hk hq ((g.flag hq).symm.trans ha) (.inr ht)

theorem source_sides (hq : q ∈ H.sourceBook L a) : H.HoldsSides d k q.top := by
  rw [g.source_eq] at hq
  obtain ⟨v,_,hv,rfl⟩ := in_squash.mp hq
  exact g.border_sides h hk hv

theorem child_sides (hq : q ∈ H.sourceBook L a) (ha : A ∈ q.kids) :
    H.HoldsSides d k A := by
  obtain ⟨R,hr,hi⟩ := g.plan.regional_layout.child_tree hq ha
  rcases hr.head_or_tip with ht|⟨v,hv,rfl⟩
  · intro b x z hx hz ha hb
    exact False.elim (Rat.not_lt.mpr (show H.coarseBott d x z ≤ 0 by rw [ht _ _ ha hb];exact Rat.le_refl)
      (h.side_separated hk hx hz))
  · exact g.source_sides h hk (hi _ hv)

end Prepared
end ConstrainedForest.Instance.TrailSystem
