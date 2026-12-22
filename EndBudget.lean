import LargeCoverage
/-! Budget for every uncovered child at the original large mergers. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal
theorem tails_arith {a b l v w x : Rat}
    (ha : a ≤ 8*(l+10)*b) (hb : b ≤ 7000*v*w)
    (hc : 10000000*(l+10)*v ≤ x) (hl : 0 ≤ l) (hv : 0 < v) (hw : 0 < w) :
    a ≤ x*w := by
  have hn : 0 ≤ 8*(l+10) := by grind
  have := Rat.mul_le_mul_of_nonneg_left hb hn
  have := Rat.mul_le_mul_of_nonneg_right hc (Rat.le_of_lt hw)
  have hg := Rat.mul_nonneg (Rat.le_of_lt hv) (Rat.le_of_lt hw)
  have := Rat.mul_nonneg hl hg
  grind

theorem long_arith {l x : Rat} {k m : Nat}
    (he : l*x=1) (hx : 0 < x) (hm : l*(m:Rat) ≤ k) : (m:Rat) ≤ x*(k:Rat) := by
  have ht := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt hx)
  rwa [← Rat.mul_assoc,Rat.mul_comm x l,he,Rat.one_mul] at ht

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {s : I.Site} {W C F T : Rat} {N : PairSolver I}
namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) (hn : Matching.Edmonds N)
include h hi hn

theorem end_budget (hf : F ≤ C + H.largeBill d M N) :
    H.largeSum d (fun q => ((H.omitted d M (H.largeLinks d M N) q N).length:Rat)) ≤ ξ*W := by
  refine tails_arith ?_ (h.chain_budget hi hn hf) chain_tails Rat.natCast_nonneg nu_pos hi.positive
  rw [← largeSum_mul]
  exact h.placed.large_mono fun _ hq hb => h.placed.coverage h.ready hq hn hb _

theorem number_budget :
    H.largeSum d (fun q => ((H.blocks d M (H.largeLinks d M N) q N).length:Rat)) ≤ 3*ξ*W := by
  have hk : H.largeSum d Branch.k ≤ 3*W := by
    apply Rat.le_trans (h.placed.restrict_large (fun _ _ => Rat.natCast_nonneg))
    have he : rs (H.book d) (fun q => q.p*q.k) = rs (H.book d) Branch.weight :=
      rs_congr (fun _ _ => Rat.mul_comm _ _)
    exact he.symm ▸ hi.weight
  have ht := Rat.mul_le_mul_of_nonneg_left hk (Rat.le_of_lt xi_pos)
  rw [← largeSum_mul,← Rat.mul_assoc,Rat.mul_comm ξ 3] at ht
  apply Rat.le_trans _ ht
  apply h.placed.large_mono
  intro q hq hb
  apply long_arith chainSize_eq xi_pos
  rw [← Rat.natCast_mul,Rat.natCast_le_natCast]
  exact Nat.le_trans (h.placed.block_size h.ready hq hn hb _).1
    (h.placed.block_pieces h.ready hq hn hb _).flat.size
end Arena
end Instance.TrailSystem
end ConstrainedForest
