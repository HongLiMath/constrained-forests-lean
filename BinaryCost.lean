import RateRoom
/-! The total binary contribution at all sixty-four levels is at most thirteen times the ordinary base, up to the small error. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h hi

theorem binary_cost (ht : I.Tested s.y (H.inkRows d M)) (hd : Nonneg H.P d)
    (hf : H.TrailBound d) (hc : H.Compared d C F (H.binaryTrial d M L a S))
    (hb : H.baseGap d L a S C F ≤ uPower 35*W) :
    rs levels (fun j => H.binaryPrice d M L a j S) ≤ 13*H.Wzero L a + 64*(uPower 20*W) := by
  have hw := Rat.le_of_lt hi.positive
  have he := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hb
    (show (0:Rat) ≤ 1000000000 by decide +kernel)) (separated_scales (by decide : 20 < 35) hw)
  have hh := divide_unit (i:=89) beta_unit (t.prepared.two_prices h hi).2.2.2 hw
  exact binary_numbers t.ordinary_nn (Rat.mul_nonneg (up_nn _) hw) he
    (separated_scales (by decide : 20 < 89) hw) (t.binary_joint h hi ht hd hf hc) hh
#print axioms binary_cost

end Sampled
end ConstrainedForest.Instance.TrailSystem
