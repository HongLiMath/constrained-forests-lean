import Hooks
/-! The cost allocated to foreign crossings pays for the exact list
of links output by the construction, with its multiplicities. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Placed
open Kruskal Rounding
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {y : I.Point}
    {p : Trail I} {q : Tile I} {j : Key I} (h : H.Placed d y)
include h

theorem hooks_per_tile (hp : p ∈ H.G) (hq : q ∈ H.tiles d p) (hj : j ∈ H.groups d) (b : Bool) :
    span (H.hooksAt d b j p q) ≤ 4*H.groupPrice d j * ind (H.breaksTile d j p q) := by
  rw [hooksAt]; split
  next he =>
    have hb := (hooked_iff.mp he).2.2
    rw [hb,ind_true,Rat.mul_one]
    have hk := h.contacts_spec hp hj hq hb
    cases b with
    | true =>
      simp only [if_true,span_cons,span_nil,Rat.add_zero]
      exact h.port_fee hp hj hq hb
    | false =>
      simp only [Bool.false_eq_true,if_false,span_cons,span_nil,Rat.add_zero]
      exact Rat.le_trans hk.2.2.1
        ((show ∀ a : Rat, 0 < a → 2*a ≤ 4*a by intros; grind) _ (h.price_pos hj))
  · exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (h.price_pos hj)))
      (ind_nonneg _)

theorem hooks_per_path (hp : p ∈ H.G) (hj : j ∈ H.groups d) (b : Bool) :
    span ((H.tiles d p).flatMap (H.hooksAt d b j p)) ≤
      4*H.groupPrice d j * H.borderCount d j p := by
  rw [span_flat,borderCount]
  split
  next he =>
    have hh : ∀ q ∈ H.tiles d p, span (H.hooksAt d b j p q) = 0 := by
      intro q _
      simp [hooksAt,hooked,he]
    rw [rs_eq_zero hh,Rat.mul_zero]; exact Rat.le_refl
  · rw [countAt,crossCount,← rs_smul]
    exact rs_mono (fun _ hq => h.hooks_per_tile hp hq hj b)

theorem hooks_budget (hj : j ∈ H.groups d) (b : Bool) :
    span (H.hooks d b j) ≤ 4*H.groupPrice d j * H.bCount d j := by
  rw [hooks,span_flat,bCount,← rs_smul]
  exact rs_mono (fun _ hp => h.hooks_per_path hp hj b)
theorem foreign_inside_nn (j : Key I) : 0 ≤ H.foreignInside d j := by
  apply rs_nonneg
  intro p hp
  apply rs_nonneg
  intro q hq
  unfold foreignPiece
  split
  · exact h.tile_len hp hq
  · exact Rat.le_refl
theorem hooks_paid (hj : j ∈ H.groups d) (b : Bool) :
    I.copySize * span (H.hooks d b j) ≤ H.outsideFund d j := by
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt I.copy_pos)
  have he := h.hooks_budget hj b
  rw [← Rat.zero_add (span (H.hooks d b j))]
  exact price_add (h.foreign_inside_nn j) he

theorem total_hooks : I.copySize * span ((H.groups d).flatMap (H.hooks d true)) ≤ H.allFunds d := by
  rw [span_flat,← rs_smul]
  exact rs_mono (fun _ hj => h.hooks_paid hj true)
end ConstrainedForest.Instance.TrailSystem.Placed
