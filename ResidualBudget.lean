import EndBudget
/-! Weight left at the exceptional tops after the long blocks are contracted. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {s : I.Site} {W C F T : Rat} {N : PairSolver I}
theorem Arena.residual_budget (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : Matching.Edmonds N) (hf : F ≤ C + H.largeBill d M N) :
    H.largeSum d (fun q => H.residualArity d M (H.largeLinks d M N) q N) ≤ 4*ξ*W := by
  unfold residualArity
  rw [largeSum_add]
  exact (show ∀ a b x w : Rat, a ≤ x*w → b ≤ 3*x*w → a+b ≤ 4*x*w by intros; grind)
    _ _ _ _ (h.end_budget hi hn hf) (h.number_budget hi hn)
end ConstrainedForest.Instance.TrailSystem

#print axioms ConstrainedForest.Instance.TrailSystem.Arena.residual_budget
