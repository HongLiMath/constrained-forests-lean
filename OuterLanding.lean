import OuterUnion
/-! The new visible edge is wholly inside the union. Its replacement partner is wholly outside. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

open Trades
variable {E E' : List (Rise I.n)} {m : Move I} {h₁ h₂ : Link I}

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi

include ht in
theorem outer_zero (hj : j ∈ levels) (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o v r) (hv : v ∈ H.visible d M L a j S)
    (hq : q ∈ H.stops d M L a j S o) :
    H.need (H.outerUnion d M L a j S o v q)=false := by
  apply need_zero (sub_cup (wing_sub _ _ _) (sub_trans (Bright.inside (request_mem hq true))
    (t.joined.subset_block (post_bright (retained_post ho)).block)))
  exact t.topside_zero h hi ht hj ho hp hv hq rfl rfl (t.off_disjoint ho hp)

theorem first_lands (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o v r)
    (hq : q ∈ H.stops d M L a j S o) (he : v.owns (some i.1) (some i.2)=true)
    (hc : straddles (H.tip d M L a j S o true) i=true) :
    H.outerUnion d M L a j S o v q i.1=H.outerUnion d M L a j S o v q i.2 := by
  have hv := (serving_ord ho hp).1
  obtain ⟨x,z,hz,hx,hh⟩ := t.straddle_order hv he hc
  have hu : H.offPiece d M L a S o v x ≠ H.offPiece d M L a S o v z :=
    t.owner_wings hv hz _
  have hd := t.off_disjoint ho hp x (t.tip_sub h hi (retained_post ho) true x hx)
  have hn : H.offPiece d M L a S o v z=true := by
    cases ha : H.offPiece d M L a S o v z <;> grind
  have hy := (t.end_orientation h hi (retained_post ho) hq true).1 x hx
  rcases hh with rfl|rfl <;> simp [outerUnion,cup,hn,hy]

theorem second_lands (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o v r)
    (hq : q ∈ H.stops d M L a j S o) (he : r.owns (some i.1) (some i.2)=true)
    (hc : straddles (H.tip d M L a j S o false) i=true) :
    H.outerUnion d M L a j S o v q i.1=H.outerUnion d M L a j S o v q i.2 := by
  have hr := (serving_ord ho (partner_swap hp)).1
  obtain ⟨x,z,hz,hx,hh⟩ := t.straddle_order hr he hc
  have hu := t.tip_sub h hi (retained_post ho) _ _ hx
  have hd := t.off_disjoint ho hp x hu
  have hn := t.off_avoid ho hp hz hu
  have hy := t.miss_opposite h hi (b:=true) ho (partner_swap hp) hq hz hx
  rcases hh with rfl|rfl <;> simp [outerUnion,cup,hn,hd,hy.1,hy.2]

end Sampled
end ConstrainedForest.Instance.TrailSystem
