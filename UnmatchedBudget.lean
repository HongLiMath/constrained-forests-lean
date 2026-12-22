import MatchedSize
/-! Last row of the large-merger ledger. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
theorem largeSum_half (f : Branch I.n → Rat) :
    H.largeSum d (fun q => f q/2) = H.largeSum d f/2 := by
  apply (show ∀ x y : Rat, 2*x=y → x=y/2 by
    intro x y he; have := twice_half y; grind)
  rw [← largeSum_mul]
  simp only [twice_half]

variable {H d} {M : Engine I} {y : I.Point} {W C F T : Rat}
    {s : I.Site} {N : PairSolver I} {S : Choice I}
theorem Priced.sum_arity (h : H.Priced d) :
    H.largeSum d Branch.k ≤ rs (H.book d) Branch.weight := by
  apply Rat.le_trans (h.restrict_large (fun _ _ => Rat.natCast_nonneg))
  exact rs_mono fun q _ => by rw [Branch.weight,Rat.mul_comm]; exact Rat.le_refl

theorem Placed.unmatched_sum (h : H.Placed d y) (hm : H.Ready M)
    (hn : Matching.Edmonds N) (xs : List (Link I)) :
    H.largeSum d (fun q => H.unmatched d M xs q N) ≤
      H.largeSum d (H.blockCount d M xs) + 3/2*ν*rs (H.book d) Branch.weight +
      H.largeSum d (H.blockDegree d M xs)/2 := by
  have ht := h.large_mono (f:=fun q => H.unmatched d M xs q N)
    (g:=fun q => H.blockCount d M xs q+3/2*ν*q.k+H.blockDegree d M xs q/2)
    (fun _ hq _ => h.unmatched_local hm hq hn xs)
  rw [largeSum_add,largeSum_add,largeSum_half,largeSum_mul] at ht
  exact Rat.le_trans ht (price_add (price_add Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_left h.sum_arity
      (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt nu_pos)))) Rat.le_refl)

theorem Arena.unmatched_budget (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hs : H.Acceptable d M S) (hn : Matching.Edmonds N) :
    H.largeSum d (fun q => H.unmatched d M (H.allChosen d S) q N) ≤ 50*ν*W :=
  Rat.le_trans (h.placed.unmatched_sum h.ready hn _) (h.mark_budget hi hs).2.2.2
end ConstrainedForest.Instance.TrailSystem
#print axioms ConstrainedForest.Instance.TrailSystem.Arena.unmatched_budget
