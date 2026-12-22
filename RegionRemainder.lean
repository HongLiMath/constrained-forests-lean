import RegionCost
/-! Only a 1/128 fraction of the ordinary price can be lost below the regional threshold. -/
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
include t h

omit t h in
theorem ordinary_sum (H : I.TrailSystem) (L : Book I.n) (a : I.Cut → Bool) :
    rs (H.ordList L a) Branch.p = H.Wzero L a := by
  rw [ordList,rs_filter,Wzero]
  apply rs_congr
  intro r _
  cases ha : sourceFlag L a r.top <;> simp [sourceFace,ha]

omit t h in
theorem fraction_live {x : Rat} (hh : x ≤ 1) :
    x ≤ ind (decide (1 ≤ 128*x)) + 1/128 := by
  by_cases hh' : 1 ≤ 128*x
  · simp only [ind,decide_eq_true_iff,if_pos hh']
    grind
  simp only [ind,decide_eq_true_iff,if_neg hh']
  grind

theorem region_remainder (j : Nat) :
    H.regionPrice d M L a j S ≤ rs (H.regionTargets d M L a j S) Branch.p +
      (1/128)*H.Wzero L a := by
  rw [regionPrice,regionTargets,rs_filter,←ordinary_sum,←rs_smul,←rs_add]
  apply rs_mono
  intro q hq
  rw [←Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_right (fraction_live (t.region_total h hq j))
    (Rat.le_of_lt (t.ord_pos hq))

omit t h in
theorem regional_budget {x y z : Rat} (hw : 0 ≤ W) (hx : x ≤ uPower 35*W)
    (hy : y ≤ 220000000000*μ*W) (hz : z ≤ 49152*(x+y)) : z ≤ (6/10000)*W := by
  have hu : uPower 35 ≤ μ := hp_anti (show 64 ≤ 2200*35 by decide +kernel)
  have hn : 49152*(μ+220000000000*μ) ≤ 6/10000 := by decide +kernel
  apply Rat.le_trans hz
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right hn hw)
  rw [Rat.mul_assoc,Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_left
    (price_add (Rat.le_trans hx (Rat.mul_le_mul_of_nonneg_right hu hw)) hy) (by decide +kernel)

end Sampled
end ConstrainedForest.Instance.TrailSystem
