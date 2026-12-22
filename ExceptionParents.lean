import Exceptions
/-! The three exceptions cost at most 210 mu times W in parent prices, before the two purchases. -/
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
include t h hi

include ht hn in
theorem exceptional_parents (hj : j ∈ levels) (hw : H.massCost=W)
    (hb : H.Dstar d ≤ gammaCF^90*H.massCost) (hf : H.TrailBound d)
    (hc : H.Compared d C F (H.diffuseTrial d M L a N j)) :
    rs (H.exceptionList d M L a j S) parentPrice ≤ 210*μ*W := by
  have hu : InSet (H.diffuseList d M L a j)
      ((H.exceptionList d M L a j S).filter (H.spread d M L a j)) := by
    intro o ho
    obtain ⟨he,hg⟩ := List.mem_filter.mp ho
    exact t.post_diffuse h hi ht (List.mem_filter.mp he).1 hg
  have he := Rat.le_trans (rs_included ((t.exceptional_simple j).filter _) hu
    (f:=parentPrice) (fun _ ho => Rat.le_of_lt (t.ord_pos (diffuse_parent ho))))
    (t.diffuse_bound h hi hn hj hf hc)
  have hg := t.concentrated_cost h hi hj hw hb
  have hz := Rat.le_of_lt hi.positive
  have h1 : uPower 80*W ≤ μ*W :=
    Rat.mul_le_mul_of_nonneg_right (hp_anti (by decide +kernel : 64 ≤ 2200*80)) hz
  have h2 : uPower 60*W ≤ μ*W :=
    Rat.mul_le_mul_of_nonneg_right (hp_anti (by decide +kernel : 64 ≤ 2200*60)) hz
  rw [rs_parts _ (H.spread d M L a j),Rat.mul_assoc]
  rw [Rat.mul_assoc (200:Rat)] at hg
  exact (show ∀ a b c z : Rat, a ≤ z → b ≤ 2*c+200*z → c ≤ z → 0 ≤ z →
    a+b ≤ 210*z by intros;grind) _ _ _ _ (Rat.le_trans he h1) hg h2
      (Rat.mul_nonneg (Rat.le_of_lt mu_spec.1) hz)
#print axioms exceptional_parents

end Sampled
end ConstrainedForest.Instance.TrailSystem
