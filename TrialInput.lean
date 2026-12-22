import JointPlans
/-! Recover the common input inequalities for both bounded-arity trials. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata
theorem trial_extract {A E J B N D V T R C O X Z W F U l : Rat}
    (ha : 0 ≤ A) (he : 0 ≤ E) (hj : 0 ≤ J) (hb : 0 ≤ B)
    (hn : 0 ≤ N) (hd : 0 ≤ D) (hv : 0 ≤ V) (ht : 0 ≤ T)
    (hr : 0 ≤ R) (hc : 0 ≤ C) (ho : 0 ≤ O) (hx : 0 < X)
    (hl : 0 < l) (hw : 0 < W)
    (h : A+gap Z W+E+J+B+N+D+(C+R+gap W F+V+T)+(X+l+O)*W ≤ U*W) :
    E+J+C+gap W F+gap Z W ≤ U*W ∧ X+O ≤ U ∧ A ≤ U*W := by
  have := Rat.mul_nonneg (Rat.le_of_lt hx) (Rat.le_of_lt hw)
  have := Rat.mul_nonneg (Rat.le_of_lt hl) (Rat.le_of_lt hw)
  have := Rat.mul_nonneg ho (Rat.le_of_lt hw)
  have := gap_nonneg Z W
  have := gap_nonneg W F
  have hh : (X+O)*W ≤ U*W := by grind
  exact ⟨by grind,Rat.le_of_mul_le_mul_right hh hw,by grind⟩

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (s : I.Site)
    (L : Book I.n) (W C F z : Rat)

structure TrialInput : Prop where
  history : H.Coarse d L
  positive : 0 < W
  pre : 0 ≤ C
  total : rs L (Strata.cost (H.market d M)) + H.Jex d M+C+gap W F+gap (base L) W ≤ z*W
  root : H.rootError d M ≤ z
  overhead : χ + H.overhead s ≤ z

variable {H d M s W C F L z} {T : Rat}
theorem Arena.trial_start (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) :
    H.TrialInput d M s (H.book d) W C F ConstrainedForest.tolerance ∧
    H.peakFee d ≤ ConstrainedForest.tolerance*W := by
  have hp := h.placed
  have hm := h.ready
  have hg := hp.excess_account hm
  let o : Key I → Bool := fun _ => false
  obtain ⟨h1,h2,h3⟩ := trial_extract hp.peak_bounds.1
    (Rat.le_trans hg.1 hg.2) (hp.extra_bound hm).1
    (show 0 ≤ H.badTotal d M (H.book d) from
      rs_nonneg (fun _ hq => hp.bad_nn hm hp.coarse hq)) (hp.gray_bound hm).1
    (show 0 ≤ H.Jdir d o from rs_nonneg (fun _ hj => hp.dir_nonneg hj _))
    (gap_nonneg W (mst H.P d)) hi.time (root_bounds hp.nonneg).1 hi.pre h.overhead_nn
    chi_pos lC_pos hi.positive (Z:=base (H.book d)) (F:=F) (U:=ConstrainedForest.tolerance)
    (hi.errors o)
  have hh : 12*lambdaCF ≤ ConstrainedForest.tolerance :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left lambda_outer (by decide +kernel))
      (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (by decide +kernel)
        (Rat.le_of_lt outerFactor_pos)) initial_absorb)
  exact ⟨⟨hp.coarse,hi.positive,hi.pre,h1,Rat.le_trans hi.near_root.2 hh,h2⟩,h3⟩
end Instance.TrailSystem
end ConstrainedForest
