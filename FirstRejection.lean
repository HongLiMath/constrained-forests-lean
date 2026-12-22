import FirstRetained
/-! Charging the full weights of rejected original mergers to the savings of the tested trial. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n)

variable {H d M N q} {L : Book I.n} {A B : I.Cut} {r : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
include h hi ht hn

theorem first_rejection (hf : F ≤ C+rs
    (H.discounted d (H.firstRegions d M) (H.firstSources d M N)) (Link.length H d)) :
    rs (H.book d) (fun q => if H.firstUndo d M N q then q.weight else 0) ≤
      firstPower 80*W := by
  have v := h.placed.first_trial h.ready
  have hh := v.trial_bound h (h.common_input hi) (Rat.le_of_lt firstSlack_pos)
    firstRate_bounds.1 firstRate_bounds.2.2.2.2 (h.first_rates hi ht hn) hf (fp_pos 15)
    (Rat.natCast_nonneg (a:=arityLimit)) (fun _ hq ha =>
      Rat.natCast_le_natCast.mpr (h.placed.first_size hq ha))
  apply Rat.le_of_mul_le_mul_left _ (fp_pos 15)
  apply Rat.le_trans hh
  rw [←Rat.mul_assoc,←Rat.mul_assoc,Rat.mul_comm _ 11,Rat.mul_assoc 11 (arityLimit:Rat) firstSlack,
    ←Rat.mul_assoc (firstPower 15) (firstPower 80) W]
  change 11*((arityLimit:Rat)*firstPower (99+1))*W ≤ firstPower 15*firstPower 80*W
  rw [fp_cancel,←fp_add]
  exact Rat.mul_le_mul_of_nonneg_right
    ((show ∀ x y : Rat, 0 ≤ x → 100*x ≤ y → 11*x ≤ y by intros; grind)
      _ _ (fp_nn _) (fp_bound (by decide))) (Rat.le_of_lt hi.positive)

#print axioms first_rejection

end Arena
end ConstrainedForest.Instance.TrailSystem
