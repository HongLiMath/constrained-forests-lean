import BrightPair
/-! Joining the opposite wing of a visible serving group to either wing of a requested edge. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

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
theorem topside_zero (hj : j ∈ levels) (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o v r) (hv : v ∈ H.visible d M L a j S)
    (hq : q ∈ H.stops d M L a j S o)
    (hu : U=wing H.P (H.splitLabel d M L a S v) b)
    (he : V=wing o.child (H.splitLabel d M L a S q) c)
    (hd : disj o.child U) : I.f (cup U V)=false := by
  have hu' := flank_iff.mpr ⟨v,hv,b,hu⟩
  have hv' := flank_iff.mpr ⟨q,hq,c,he⟩
  have hs := Bright.inside hv'
  have ha : disj U V := disj_symm (fun x hx => hd _ (hs x hx))
  have hm := (visible_iff.mp hv).1
  have wb := post_bright (retained_post ho)
  apply t.bright_pair_zero h hi ht hj ha (t.visible_bright j) wb hu' hv'
  · have hc := (t.pair_support h hi hj (retained_post ho) hp).serves q hq c
    rw [←he] at hc
    exact Rat.le_trans hc (Rat.mul_le_mul_of_nonneg_left (t.owner_shared h hm hu ha) (by decide +kernel))
  · intro hx
    have hl : H.recordedCut d M L a H.P U < betaAt j := by rw [hu];exact t.root_trace h hv b
    have hb := t.outer_paint h wb.block hs hm (t.serving_cross ho hp) hu hx
      ((show ∀ x b : Rat, x < b → 4*b ≤ 1 → x < 1 by intros;grind) _ _ hl (beta_small _))
    exact (show ∀ z x y b : Rat, z ≤ x+y → x ≤ 2*b → y < b → 0 < b → z ≤ 100*b by
      intros;grind) _ _ _ _ hb (wb.one_paint t h hv' hd hx) hl (beta_pos j)
#print axioms topside_zero

end Sampled
end ConstrainedForest.Instance.TrailSystem
