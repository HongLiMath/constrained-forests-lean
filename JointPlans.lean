import RefiningPass
/-! Combining the large construction with any small regular refinements. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : PairSolver I) (F : Branch I.n → Book I.n)

def combined (q : Branch I.n) :=
  if H.large d q then H.bigPlan d M (H.largeLinks d M N) q N else F q

def combinedBook := Strata.splice H.P (H.book d) (H.combined d M N F)

structure LocalPlans : Prop where
  refines : ∀ q ∈ H.book d, H.large d q = false → Refinement q (F q)
  added : ∀ q ∈ H.book d, H.large d q = false → ∀ r ∈ F q, r.top ≠ q.top → H.smallSquare d M r.top

variable {H d M N F} {q r : Branch I.n} {y : I.Point} {s : I.Site}
    {W C J T : Rat}

theorem identity_plans (h : H.Priced d) (M : Engine I) :
    H.LocalPlans d M (fun q => [q]) := by
  refine ⟨fun _ hq _ => Refinement.keep (h.coarse.member _ hq).2.1,?_⟩
  intro q _ _ r hr he
  exact False.elim (he (congrArg Branch.top (List.mem_singleton.mp hr)))

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hn : Matching.Edmonds N)
    (hf : H.LocalPlans d M F)
include h hm hn hf

theorem combined_pass :
    Refining (H.coarseBott d) H.P (H.book d) (H.combined d M N F) := by
  refine ⟨h.coarse,?_⟩
  intro q hq
  rw [combined]
  split
  next hb => exact h.large_price hm hq hn hb _
  next hb => exact hf.refines _ hq (Bool.eq_false_iff.mpr hb)

theorem combined_error :
    rs (H.combinedBook d M N F) (Strata.cost (H.market d M)) ≤
      H.initError d M+2*squareK*rs (H.book d) Branch.weight := by
  apply (h.combined_pass hm hn hf).extra (Rat.le_of_lt squareK_pos)
  intro q hq r hr he
  rw [combined] at hr
  split at hr
  next hb => exact (h.large_inserted hm hq hn hb hr he).parent
  next hb => exact hf.added _ hq (Bool.eq_false_iff.mpr hb) _ hr he
end Placed
end ConstrainedForest.Instance.TrailSystem
