import ExceptionTrial
/-! Price of all the stopped edges in clean exceptional blocks, using only the two indicated comparisons. -/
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

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi ht hn

omit t h hi ht hn in
theorem exception_numbers {x y z : Rat} (hw : 0 ≤ W) (hx : x ≤ uPower 35*W)
    (hy : y ≤ 500*μ*W) (hz : z ≤ 15*(x+y)) : z ≤ (1/1000000)*W := by
  have hu : uPower 35 ≤ μ := hp_anti (show 64 ≤ 2200*35 by decide +kernel)
  have hn : 15*(μ+500*μ) ≤ 1/1000000 := by decide +kernel
  apply Rat.le_trans hz
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right hn hw)
  rw [Rat.mul_assoc,Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_left
    (price_add (Rat.le_trans hx (Rat.mul_le_mul_of_nonneg_right hu hw)) hy) (by decide +kernel)

theorem exception_estimate (hj : j ∈ levels) (hw : H.massCost=W)
    (hb : H.Dstar d ≤ gammaCF^90*H.massCost) (hf : H.TrailBound d)
    (hg : H.baseGap d L a S C F ≤ uPower 35*W)
    (hc : H.Compared d C F (H.diffuseTrial d M L a N j))
    (he : H.Compared d C F (H.exceptionTrial d M L a j S)) :
    rs (H.cleanExceptions d M L a j S) (H.stopPrice d M L a j S) ≤ (1/1000000)*W :=
  exception_numbers (Rat.le_of_lt hi.positive) hg
    (t.exception_cost h hi ht hn hj hw hb hf hc) (t.exception_save h hi ht hf he)
#print axioms exception_estimate

end Sampled
end ConstrainedForest.Instance.TrailSystem
