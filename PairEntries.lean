import SharedVolumes
/-! The local pair matrix is symmetric with zero diagonal and has the required row deficits. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {q : Branch I.n} {P A B C : I.Cut} {U V S : Position I}
    {s : I.Site} {y : I.Point} {t e : Rat}

theorem disjoint_children (hd : Division P V) (ha : A ∈ V) (hi : InSet V U) (hn : A ∉ U) :
    disj A (unite U) := by
  have ht := Disjoint_unions hd (one_in ha) hi (by simpa using hn)
  rwa [unite_single] at ht
theorem pair_row (hd : Division P V) (ha : A ∈ V) (hu : Subfamily V U) (hn : A ∉ U) :
    rs U (H.pairMass d M A) = H.shared d M A (unite U) := by
  rw [←shared_sum (hd.limit hu) (disjoint_children hd ha hu.incl hn)]
  apply rs_congr
  intro B hb
  exact if_neg (fun he : A=B => hn (he.symm ▸ hb))

theorem pair_outer (hd : Division P V) (ha : A ∈ V) :
    rs V (H.pairMass d M A) = H.shared d M A (unite (FG.without V A)) := by
  rw [←pair_row hd ha (FG.without_sub hd.unique _) (by simp),FG.without,rs_filter]
  apply rs_congr
  intro B _
  by_cases ht : B=A
  · subst B
    simp [pair_diag]
  · simp [ht]

variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem Placed.pair_matrix (V : Position I) : Matrix V (H.pairMass d M) := by
  refine ⟨?_,fun _ _ _ _ => pair_symm _ _,fun _ _ => pair_diag _⟩
  intro A _ B _
  unfold pairMass
  split
  · exact Rat.le_refl
  · exact eval_nonneg (h.market_ok hm).nn (fun _ _ => ind_nonneg _)

theorem Placed.shared_le (hd : disj A P) : H.shared d M A P ≤ H.bar d M A := by
  rw [←market_cut]
  apply rs_mono
  intro a ha
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.market_ok hm).nn _ ha)
  apply ind_mono
  intro he
  have h1 := up_disj hd a.x
  have h2 := up_disj hd a.y
  simp only [joins,Bool.or_eq_true,Bool.and_eq_true] at he
  grind

theorem Placed.pair_out_nn (hd : Division P V) (ha : A ∈ V) :
    0 ≤ out (H.bar d M) (H.pairMass d M) V A := by
  rw [out,pair_outer hd ha]
  have := h.shared_le hm (disjoint_children hd ha (FG.without_sub hd.unique A).incl (by simp))
  exact (show ∀ a b : Rat, a ≤ b → 0 ≤ b-a by intros; grind) _ _ this
end ConstrainedForest.Instance.TrailSystem
