import LargeWeights
/-! Extract nonnegative individual charges and the total slack
available to compare any tested candidate with the incumbent. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata
theorem extract_initial {A E J B N D V T R C O X Z W F U l : Rat}
    (ha : 0 ≤ A) (he : 0 ≤ E) (hj : 0 ≤ J) (hb : 0 ≤ B)
    (hn : 0 ≤ N) (hd : 0 ≤ D) (hv : 0 ≤ V) (ht : 0 ≤ T)
    (hr : 0 ≤ R) (hc : 0 ≤ C) (ho : 0 ≤ O) (hx : 0 < X)
    (hl : 0 < l) (hw : 0 < W)
    (h : A+gap Z W+E+J+B+N+D+(C+R+gap W F+V+T)+(X+l+O)*W ≤ U*W) :
    E ≤ U*W ∧ J+B ≤ U*W ∧ C+Z-F ≤ U*W ∧
    E+J+B+C+Z-F ≤ U*W ∧ T ≤ U*W ∧ D ≤ U*W ∧ N ≤ U*W ∧ O*W ≤ U*W := by
  have := Rat.mul_nonneg (Rat.le_of_lt hx) (Rat.le_of_lt hw)
  have := Rat.mul_nonneg (Rat.le_of_lt hl) (Rat.le_of_lt hw)
  have := Rat.mul_nonneg ho (Rat.le_of_lt hw)
  have := gap_nonneg Z W
  have := gap_nonneg W F
  have := (gap_le.mp (Rat.le_refl (a:=gap Z W))).1
  have := (gap_le.mp (Rat.le_refl (a:=gap W F))).1
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (s : I.Site)
    (W C F T : Rat)
def slack := C + base (H.book d) - F
structure Credit : Prop where
  error : H.initError d M ≤ ConstrainedForest.tolerance*W
  edge : H.Jex d M + H.badTotal d M (H.book d) ≤ ConstrainedForest.tolerance*W
  trial : H.slack d C F ≤ ConstrainedForest.tolerance*W
  all : H.initError d M + H.Jex d M + H.badTotal d M (H.book d) +
    C + base (H.book d) - F ≤ ConstrainedForest.tolerance*W
  time : T ≤ ConstrainedForest.tolerance*W
  direction : ∀ o, H.Jdir d o ≤ ConstrainedForest.tolerance*W
  gray : H.Jng d M ≤ ConstrainedForest.tolerance*W
  overhead : H.overhead s*W ≤ ConstrainedForest.tolerance*W

variable {H d M s W C F T}
theorem Arena.credit (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) :
    H.Credit d M s W C F T := by
  have hp := h.placed
  have hm := h.ready
  have hg := hp.excess_account hm
  have aux := fun o : Key I → Bool => extract_initial hp.peak_bounds.1
    (Rat.le_trans hg.1 hg.2) (hp.extra_bound hm).1
    (show 0 ≤ H.badTotal d M (H.book d) from
      rs_nonneg (fun _ hq => hp.bad_nn hm hp.coarse hq)) (hp.gray_bound hm).1
    (show 0 ≤ H.Jdir d o from rs_nonneg (fun _ hj => hp.dir_nonneg hj _))
    (gap_nonneg W (mst H.P d)) hi.time (root_bounds hp.nonneg).1 hi.pre h.overhead_nn
    chi_pos lC_pos hi.positive (Z:=base (H.book d)) (F:=F) (U:=ConstrainedForest.tolerance)
    (hi.errors o)
  obtain ⟨a,b,c,e,t,_,g,k⟩ := aux (fun _ => false)
  exact ⟨a,b,c,e,t,fun o => (aux o).2.2.2.2.2.1,g,k⟩
end Instance.TrailSystem
end ConstrainedForest
