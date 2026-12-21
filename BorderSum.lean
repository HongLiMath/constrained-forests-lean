import BorderTest
/-! Sum the individual minimum costs. Foreign tests are paid on a
different group's trail only on tiles fully inside the closed band. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
theorem band_minimum {s p x t c a b : Rat}
    (he : s = t*p) (ht : x ≤ t) (hp : 0 < p) (hc : 0 ≤ c)
    (hm : (topBand s-s)*c ≤ a) (ha : a ≤ p*b) : x*c ≤ 10*b := by
  have hw := (band_arith s).2
  have hu : 10*(topBand s-s) = t*p := by grind
  have hh := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hm ha) (show (0:Rat) ≤ 10 by decide +kernel)
  rw [← Rat.mul_assoc,hu] at hh
  have hx := Rat.mul_le_mul_of_nonneg_right ht hc
  apply Rat.le_trans hx
  apply Rat.le_of_mul_le_mul_right _ hp
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)

def allBill := I.copySize * rs (H.groups d) (H.testBill d)
def allForeign := I.copySize * rs H.G (fun p => rs (H.groups d) (H.foreignTotal d p))

variable {H d} {p : Trail I} {j : Key I} {y : I.Point}
namespace Placed
variable (h : H.Placed d y)
include h
theorem band_bill (hj : j ∈ H.groups d) :
    χ*H.testBill d j ≤ 10*rs H.G (H.budgetAt d j) := by
  have he := (h.minimize hj (H.objective d j)).2
  apply band_minimum (show H.sigma d j = H.theta d (H.groupPrice d j)*H.groupPrice d j by rfl)
    (H.theta_range _ _).1 (h.price_pos hj) (h.bill_nn hj) he
  unfold objective
  rw [area_rs,← rs_smul]
  exact rs_mono (fun _ hp => h.charge_mean hp hj)

theorem budget_sum (hp : p ∈ H.G) :
    rs (H.groups d) (fun j => H.budgetAt d j p) ≤
    6*H.excessLength d p + rs (H.groups d) (H.foreignTotal d p) := by
  let f := fun j => if H.own d j p then 6*H.excessLength d p else 0
  have hn : 0 ≤ 6*H.excessLength d p := Rat.mul_nonneg (by decide +kernel) (h.excess_pos hp)
  have hv : rs (H.groups d) f ≤ 6*H.excessLength d p := by
    apply one_charge h.groups_nodup _ hn
    · intro j _
      unfold f
      split
      · exact Rat.le_refl
      · exact hn
    · intro j hj k hk h1 h2
      exact h.own_unique hp hj hk
        (by unfold f at h1; split at h1 <;> first | assumption | contradiction)
        (by unfold f at h2; split at h2 <;> first | assumption | contradiction)
  apply Rat.le_trans _ (Rat.add_le_add_right.mpr hv)
  rw [← rs_add]
  apply rs_mono
  intro j _
  have hg : 0 ≤ H.foreignTotal d p j :=
    rs_nonneg (fun _ hq => (h.foreign_nonneg hp hq j).1)
  unfold budgetAt f
  split
  · exact (show ∀ x y : Rat, 0 ≤ y → x ≤ x+y by intros; grind) _ _ hg
  · rw [Rat.zero_add]; exact Rat.le_refl

theorem sum_bills : χ*H.allBill d ≤ 60*H.endLoss d + 10*H.allForeign d := by
  have hm := rs_mono (xs:=H.groups d) (fun _ hj => h.band_bill hj)
  rw [rs_smul,rs_smul,rs_swap] at hm
  have ha := rs_mono (xs:=H.G) (fun _ hp => h.budget_sum hp)
  rw [rs_add,rs_smul] at ha
  have aux : ∀ x k a b c z : Rat, 0 ≤ k → x*a ≤ 10*b → b ≤ 6*c+z →
      x*(k*a) ≤ 60*(k*c)+10*(k*z) := by
    intro x k a b c z hk he hf
    have := Rat.mul_le_mul_of_nonneg_left he hk
    have := Rat.mul_le_mul_of_nonneg_left hf hk
    grind
  exact aux _ _ _ _ _ _ (Rat.le_of_lt I.copy_pos) hm ha

theorem sum_foreign : H.allForeign d ≤ 10*gammaCF*H.massCost + H.asideCost d := by
  have hm := rs_mono (xs:=H.G) (fun _ hp => h.total_foreign hp)
  rw [rs_add,rs_smul] at hm
  have aux : ∀ g k a b c : Rat, 0 ≤ k → a ≤ 10*g*b+c → k*a ≤ 10*g*(k*b)+k*c := by
    intro g k a b c hk he
    have := Rat.mul_le_mul_of_nonneg_left he hk
    grind
  exact aux _ _ _ _ _ (Rat.le_of_lt I.copy_pos) hm

theorem overall_bills :
    χ*H.allBill d ≤ 60*H.Dstar d + 10*(10*gammaCF*H.massCost + H.asideCost d) :=
  Rat.le_trans h.sum_bills (price_add
    (Rat.mul_le_mul_of_nonneg_left h.paid (by decide +kernel))
    (Rat.mul_le_mul_of_nonneg_left h.sum_foreign (by decide +kernel)))
end Placed
end Instance.TrailSystem
end ConstrainedForest
#print axioms ConstrainedForest.Instance.TrailSystem.Placed.overall_bills
