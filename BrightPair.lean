import OwnerWings
/-! A pair of bright cuts with high shared capacity and small coloring cost has inactive union. -/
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

omit t h hi in
theorem bright_pair_gap {x y z p r a b c u : Rat}
    (hb : 0<b) (hu : 1000000000*u ≤ b)
    (hx : x ≤ 2+2*b+3*u) (hy : y ≤ 2+2*b+3*u)
    (hz : 4096*b ≤ 2*z) (hp : p ≤ 100*b) (hr : r ≤ u)
    (ha : a=x+y-z) (hc : c=x-2+(y-2)) (ht : 4 ≤ a+10*(c+p)+r) : False := by
  grind

include ht in
theorem bright_pair_zero (hj : j ∈ levels) (hd : disj U V)
    (wu : H.Bright d M L a j S A Q) (wv : H.Bright d M L a j S B R)
    (hu : U ∈ H.allWings d M L a S A Q) (hv : V ∈ H.allWings d M L a S B R)
    (hz : etaAt j ≤ 2*H.shared d M U V)
    (hp : H.Marking d M (duo U V) → H.paintTotal d M (duo U V) ≤ 100*betaAt j) :
    I.f (cup U V)=false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  have hx := duo_mark (d:=d) hd (wu.small t h hi hu) (wv.small t h hi hv)
  have hu' : I.f (duo U V 0)=true := by rw [duo_left]; exact wu.lit_side hu
  have hv' : I.f (duo U V 1)=true := by rw [duo_right]; exact wv.lit_side hv
  have hc' : I.f (cup (duo U V 0) (duo U V 1))=true := by rw [duo_left,duo_right]; exact hc
  have hgap := h.palette_check hx (inkTest ht hx) hu' hv' hc'
  have h₁ := hx.three_total
  have h₂ := surplus_two (H:=H) (d:=d) (M:=M) (duo U V)
  rw [duo_left,duo_right] at h₁ h₂
  unfold etaAt at hz
  have h₃ : H.overhead s ≤ uPower 90 := (show ∀ x y z : Rat, 0 < x → x+y ≤ z → y ≤ z by intros;grind)
    _ _ _ chi_pos (Rat.le_trans (t.prepared.source_input h hi).overhead slack_bounds.2.2.2.1)
  exact bright_pair_gap (beta_pos j) (sub_unit hj) (wu.degree t h hi hu) (wv.degree t h hi hv)
    hz (hp hx) h₃
    h₁ h₂ hgap

end Sampled
end ConstrainedForest.Instance.TrailSystem
