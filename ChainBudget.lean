import ChainCost
/-! Aggregate number of discarded positions plus surviving chains.
All counts use the original price at each large merger. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal
theorem waste_arith {v w a b c : Rat}
    (ha : a ≤ 300*b+110*c) (hb : b ≤ 5*v*w) (hc : c ≤ 50*v*w) : a ≤ 7000*v*w := by
  grind

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {s : I.Site} {W C F T : Rat} {N : PairSolver I}

theorem Arena.chain_budget (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : Matching.Edmonds N) (hf : F ≤ C + H.largeBill d M N) :
    H.largeSum d (fun q => H.chainWaste d M (H.largeLinks d M N) q N) ≤ 7000*ν*W :=
  waste_arith (h.placed.waste_sum h.ready hn) (h.release_budget hi hn hf)
    (h.unmatched_budget hi (h.placed.selection_ok h.ready hn) hn)
end Instance.TrailSystem
end ConstrainedForest
