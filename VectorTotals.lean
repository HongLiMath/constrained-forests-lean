import VectorBill
/-! Two capacity prices before threshold scaling. Only the second uses the small excess budget. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h hi

omit g h hi in
theorem aux_price (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (b : Bool) :
    linkCost d (H.regionAux d M L a b) =
      rs (H.regionList L a) (fun r => linkCost d (H.regionVector d M L a b r)) :=
  rs_flat _ _ _

omit g in
theorem out_scale (hw : H.massCost=W) (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    rs (H.groups d) (H.outCost d) ≤ uPower 90*W := by
  have he := h.placed.out_total hb
  rw [hw] at he
  exact Rat.le_trans he (Rat.mul_le_mul_of_nonneg_right
    (hp_anti (show 2200*90 ≤ 70*L₂ by decide +kernel)) (Rat.le_of_lt hi.positive))

theorem full_vector (hf : H.TrailBound d) (hy : rs (H.groups d) (H.outCost d) ≤ uPower 90*W) :
    linkCost d (H.regionAux d M L a false) ≤ 70000000*μ*W := by
  rw [aux_price,Rat.mul_assoc]
  have he := rs_mono fun _ hr => g.full_bill h hf hr
  rw [rs_add,rs_smul,rs_smul] at he
  have hj := Rat.le_trans (g.region_j h) (g.two_prices h hi).1
  have hw := Rat.le_of_lt hi.positive
  rw [Rat.mul_assoc] at hj
  exact (show ∀ a b c u : Rat, a ≤ 1000001*b + 1000000*c → b ≤ 62*u → c ≤ u →
    0 ≤ u → a ≤ 70000000*u by intros;grind) _ _ _ _ he hj
    (Rat.le_trans (g.foreign_bill h) (Rat.le_trans hy (Rat.mul_le_mul_of_nonneg_right ninety_mu hw)))
    (Rat.mul_nonneg (Rat.le_of_lt mu_spec.1) hw)

theorem cheap_vector (hf : H.TrailBound d) (hy : rs (H.groups d) (H.outCost d) ≤ uPower 90*W) :
    linkCost d (H.regionAux d M L a true) ≤ uPower 85*W := by
  rw [aux_price]
  have he := rs_mono fun _ hr => g.restricted_bill h hf hr
  rw [rs_add,rs_smul,rs_smul] at he
  have hj := Rat.le_trans (g.region_extra h) (g.two_prices h hi).2.2.2
  have hw := Rat.le_of_lt hi.positive
  exact (show ∀ a b c u v : Rat, a ≤ 2*b+2000000*c → b ≤ u → c ≤ u →
    0 ≤ u → 1000000000*u ≤ v → a ≤ v by intros;grind) _ _ _ _ _ he hj
    (Rat.le_trans (g.foreign_bill h) hy) (Rat.mul_nonneg (up_nn _) hw)
    (separated_scales (by decide : 85 < 90) hw)
#print axioms full_vector
#print axioms cheap_vector

end Prepared
end ConstrainedForest.Instance.TrailSystem
