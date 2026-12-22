import TotalAuxiliary
/-! Weighted number and degree of large mergers, including the
rounding of the arity threshold. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal
theorem bOne_pos : 0 < bOne := hp_pos _
theorem tolerance_bOne : tolerance ≤ bOne :=
  hp_anti (show R₀ ≤ 300*R₀ by omega)

theorem pay_large {k l : Nat} {a p : Rat} {b : Bool} (ha : 0 < a)
    (he : (l:Rat)*a=1) (hp : 0 < p) :
    (if !b && decide (l ≤ k) then p else 0) ≤ a*((k:Rat)*p) := by
  split
  next h =>
    have hn := Rat.natCast_le_natCast.mpr (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2)
    have ht := Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt ha)) (Rat.le_of_lt hp)
    rw [he,Rat.one_mul,Rat.mul_comm (k:Rat),Rat.mul_assoc] at ht
    exact ht
  next =>
    exact Rat.mul_nonneg (Rat.le_of_lt ha) (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hp))

theorem pay_degree {p D : Rat} {b : Bool} (hp : 0 < p) (he : 0 ≤ D-2) :
    (if b then p else 0)*D ≤ 2*(if b then p else 0)+p*(D-2) := by
  have := Rat.mul_nonneg (Rat.le_of_lt hp) he
  split <;> grind

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {y : I.Point}
    {s : I.Site} {W C F T : Rat}
theorem Priced.big_weight (h : H.Priced d) :
    H.bigCount d ≤ bOne*rs (H.book d) Branch.weight := by
  rw [bigCount,← rs_smul]
  exact rs_mono fun q hq => pay_large (b:=H.bufferAt d q.p) (k:=q.kids.length)
    bOne_pos arityLimit_eq (h.coarse.member q hq).2.2.pos

theorem Placed.big_degree (h : H.Placed d y) (hm : H.Ready M) :
    H.bigDegree d M ≤ 2*H.bigCount d + H.topExcess d M := by
  rw [bigCount,topExcess,← rs_smul,← rs_add]
  exact rs_mono fun q hq => pay_degree (b:=H.large d q) (h.coarse.member q hq).2.2.pos
    (h.top_nonneg hm hq)

theorem InitialBounds.count_bound (h : H.InitialBounds d M s W C F T) (hp : H.Priced d) :
    H.bigCount d ≤ 3*bOne*W := by
  apply Rat.le_trans hp.big_weight
  exact (show ∀ x y a : Rat, x ≤ 3*y → 0 < a → a*x ≤ 3*a*y by
    intro x y a hx ha
    have := Rat.mul_le_mul_of_nonneg_left hx (Rat.le_of_lt ha)
    grind) _ _ _ h.weight bOne_pos
end Instance.TrailSystem
end ConstrainedForest
