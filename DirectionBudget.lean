import GreenLoss
/-! Every green path is charged in at most one orientation group.
All foreign legs are charged in both directions. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    {p : Trail I} {j : Key I} {b : Bool}

theorem no_arcs (hg : H.green d j p = false) : H.arcBill d j b p = 0 := by
  simp [arcBill,arrows,hg]

namespace Placed
variable (h : H.Placed d y) (o : Key I → Bool)
include h
theorem dir_nonneg (hj : j ∈ H.groups d) (b : Bool) : 0 ≤ H.dirBill d j b :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (rs_nonneg fun _ hs => h.loss_nn hj hs)
theorem arc_once (hp : p ∈ H.G) :
    rs (H.groups d) (fun j => H.arcBill d j (o j) p) ≤ 12*lambdaC*H.pathCost p := by
  cases he : H.anyGreen d p with
  | false =>
    have hn : ∀ j ∈ H.groups d, H.arcBill d j (o j) p = 0 := fun j hj =>
      no_arcs (Bool.eq_false_iff.mpr (fun hg =>
        Bool.noConfusion (he.symm.trans (List.any_eq_true.mpr ⟨j,hj,hg⟩))))
    rw [rs_eq_zero hn]
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt lC_pos)) (I.trail_nn _ _)
  | true =>
    obtain ⟨j,hj,hg⟩ := List.any_eq_true.mp he
    rw [rs_single h.groups_nodup hj]
    · exact h.arrow_small hj hp hg _
    · intro k hk hd
      exact no_arcs (Bool.eq_false_iff.mpr fun ht =>
        hd (h.own_unique hp hk hj (green_iff.mp ht).2.1 (green_iff.mp hg).2.1))

theorem green_total :
    I.copySize*rs (H.groups d) (fun j => rs H.G (H.arcBill d j (o j))) ≤
      12*lambdaC*H.massCost := by
  have he := rs_mono (fun p hp => h.arc_once o (p:=p) hp)
  rw [rs_smul] at he
  rw [rs_swap (H.groups d) H.G (fun j p => H.arcBill d j (o j) p),massCost,
    ← Rat.mul_assoc,Rat.mul_comm (12*lambdaC) I.copySize,Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt I.copy_pos)

theorem guest_fund (hj : j ∈ H.groups d) :
    I.copySize * span (H.guests d j) ≤ H.outsideFund d j :=
  Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (h.guest_cost j)
    ((show ∀ a b : Rat, 0 ≤ b → a ≤ a+b by intros; grind) _ _
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (h.price_pos hj))) b_count_nn)))
    (Rat.le_of_lt I.copy_pos)

theorem dir_total : H.Jdir d o ≤ 12*lambdaC*H.massCost + 2*H.allFunds d := by
  have hg := h.green_total o
  rw [← rs_smul] at hg
  unfold Jdir allFunds
  refine Rat.le_trans ?_ (price_add hg Rat.le_refl)
  rw [← rs_smul,← rs_add]
  apply rs_mono
  intro j hj
  rw [dir_identity]
  exact (show ∀ a b c z : Rat, a*c ≤ z → a*(b+2*c) ≤ a*b+2*z by
    intros; grind) _ _ _ _ (h.guest_fund hj)

theorem dir_small (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    H.Jdir d o ≤ 100*lambdaC*H.massCost := by
  have hc : wasteFactor ≤ lambdaC := hp_anti (by decide +kernel : L₂/2 ≤ 70*L₂)
  exact (show ∀ a c w x z : Rat, a ≤ 12*c*w+2*x → 0 ≤ z → z+x ≤ c*w →
      0 ≤ c*w → a ≤ 100*c*w by intros; grind) _ _ _ _ _ (h.dir_total o)
    omitted_nn (Rat.le_trans (h.core_waste hb) (Rat.mul_le_mul_of_nonneg_right hc mass_nn))
    (Rat.mul_nonneg (Rat.le_of_lt lC_pos) mass_nn)
end Placed
end ConstrainedForest.Instance.TrailSystem
