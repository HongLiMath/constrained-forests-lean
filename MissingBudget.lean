import MissingCharge
/-! The total skipped small regular weight is at most b₁^190 W. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n)

variable {H d M N q} {L : Book I.n} {A B : I.Cut} {r : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

theorem missing_scale (hw : 0 < W) :
    (arityLimit:Rat)*(ConstrainedForest.tolerance*W+ConstrainedForest.tolerance*W) ≤
      firstSlack*(firstPower 190*W) := by
  change (arityLimit:Rat)*(firstPower (299+1)*W+firstPower (299+1)*W) ≤
    firstPower 100*(firstPower 190*W)
  rw [Rat.mul_add,←Rat.mul_assoc,fp_cancel,←Rat.mul_assoc,←fp_add,←Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_right
    ((show ∀ x y : Rat, 0 ≤ x → 100*x ≤ y → x+x ≤ y by intros; grind)
      _ _ (fp_nn _) (fp_bound (by decide))) (Rat.le_of_lt hw)

theorem Arena.first_missing (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) :
    rs (H.book d) (H.firstMissing d M) ≤ firstPower 190*W := by
  apply Rat.le_of_mul_le_mul_left _ firstSlack_pos
  rw [←rs_smul]
  apply Rat.le_trans (rs_mono (fun _ hq => h.placed.missing_pointwise h.ready hq))
  rw [rs_smul,rs_add]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (price_add (Rat.le_trans h.placed.root_fee (h.trial_start hi).2) (h.credit hi).error)
    (Rat.natCast_nonneg (a:=arityLimit))) (missing_scale hi.positive)

#print axioms Arena.first_missing
end ConstrainedForest.Instance.TrailSystem
