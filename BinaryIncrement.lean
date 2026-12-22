import SiblingColor
/-! The entire increment at an ordinary parent is the landing capacity opposite its representative. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

theorem opposite (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (ha : A ∈ r.kids) (hs : sub q.top A)
    (he : H.splitLabel d M L a S q (repEdge M S r).1=b) (hx : r.top x=true) :
    wing A (H.splitLabel d M L a S q) (!b) x=(H.splitLabel d M L a S q x != b) := by
  cases hy : A x with
  | true =>
    unfold wing
    rw [hy]
    cases H.splitLabel d M L a S q x <;> cases b <;> rfl
  | false => simp [wing,hy,t.sibling_color hq hr ha hs hx hy,he]

theorem opposite_link (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (ha : A ∈ r.kids) (hs : sub q.top A)
    (he : H.splitLabel d M L a S q (repEdge M S r).1=b)
    (ho : r.owns p l=true) :
    let X := H.splitLabel d M L a S q
    (up X p != up X l)=(up (wing A X (!b)) p != up (wing A X (!b)) l) := by
  obtain ⟨x,y,U,V,rfl,rfl,hu,hv,_,hx,hy⟩ := (t.ord_legal hr).endpoints ho
  dsimp only [up]
  have hl := t.ord_legal hr
  rw [t.opposite hq hr ha hs he (hl.below _ hu _ hx),t.opposite hq hr ha hs he (hl.below _ hv _ hy)]
  cases H.splitLabel d M L a S q x <;> cases H.splitLabel d M L a S q y <;> cases b <;> rfl

include h
theorem binary_step (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (ha : A ∈ r.kids) (hs : sub q.top A)
    (he : H.splitLabel d M L a S q (repEdge M S r).1=b) :
    H.augTrace d M L a S q r.top = H.augTrace d M L a S q A +
      H.sourceCut d M r (wing A (H.splitLabel d M L a S q) (!b)) := by
  rw [t.aug_step h hq (ordinary_iff.mp hr).1 ha hs,regCharge,if_pos (ordinary_iff.mp hr).2,Rat.add_zero]
  congr 1
  unfold sourceCut
  congr 1
  funext i j
  cases ho : r.owns i j with
  | false => rfl
  | true => rw [t.opposite_link hq hr ha hs he ho]
#print axioms binary_step

end Sampled
end ConstrainedForest.Instance.TrailSystem
