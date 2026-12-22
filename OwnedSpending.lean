import LocalAuxiliary
/-! Aggregating a nonnegative local cost charges an original
occurrence at most once, including at price ties. -/
set_option autoImplicit false
namespace ConstrainedForest
open Planar Strata Off Kruskal
variable {n : Nat} {P : Mask n} {u : Table n} {L : Book n}
theorem Strata.owner_once (h : History u P L) (x y : Node n) :
    rs L (fun q => ind (q.owns x y)) ≤ 1 := by
  let f : Rat → Rat := fun p => ind (decide (0 < p))
  have hf : f 0 = 0 := by decide +kernel
  have hw := owner_sum h hf x y
  have he : rs L (fun q => ind (q.owns x y)) = rs L (fun q => f q.p * ind (q.owns x y)) := by
    apply rs_congr
    intro q hq
    simp [f,(h.member q hq).2.2.pos]
  rw [he,hw]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ind_le _) (ind_nonneg _))
    (by rw [Rat.one_mul]; exact ind_le _)

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
def localSpend (w : Link I → Rat) := rs (H.localList d M q) (fun e => e.rate H * w e)
theorem localSpend_add (f g : Link I → Rat) :
    H.localSpend d M q (fun e => f e+g e) = H.localSpend d M q f + H.localSpend d M q g := by
  simp only [localSpend,Rat.mul_add,rs_add]

variable {H d M q} {y : I.Point} {f : Link I → Rat}
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem owned_bound {L : Book I.n} (hc : H.Coarse d L) (hn : Nonnegative (H.inventory d M) f) :
    rs L (fun q => H.localSpend d M q f) ≤ H.spend d M f := by
  simp only [localSpend,localList,rs_filter,spend]
  rw [rs_swap L (H.inventory d M) (fun q e => ind (e.localAt q) * (e.rate H*f e))]
  apply rs_mono
  intro e he
  rw [rs_mul]
  have h1 := Rat.mul_le_mul_of_nonneg_right (owner_once hc e.src e.dst)
    (Rat.mul_nonneg (rate_nn h hm he) (hn _ he))
  rw [Rat.one_mul] at h1
  exact h1

theorem trouble_nn (q : Branch I.n) : 0 ≤ H.trouble d M q := by
  rw [trouble,← H.spend_eval]
  exact rs_nonneg fun _ he => Rat.mul_nonneg (rate_nn h hm he) (ind_nonneg _)

theorem bad_nn {L : Book I.n} (hc : H.Coarse d L) (hq : q ∈ L) : 0 ≤ H.badCharge d M q := by
  rw [badCharge]
  split
  · exact Rat.le_refl
  · exact Rat.mul_nonneg (Rat.le_of_lt (hc.member q hq).2.2.pos) (h.trouble_nn hm q)

theorem conflict_bound (hq : q ∈ H.book d) :
    H.localSpend d M q (H.conflictFee d q) ≤ H.badCharge d M q := by
  have hl := (h.coarse.member q hq).2.1
  have he : H.localSpend d M q (H.conflictFee d q) = H.majorPrice d q * H.trouble d M q := by
    rw [localSpend,localList,rs_filter,trouble,← H.spend_eval,spend,← rs_smul]
    apply rs_congr
    intro e _
    dsimp only
    rw [conflictFee]
    cases hb : badEdge I q e.src e.dst with
    | false => simp
    | true =>
      rw [Link.localAt,bad_owned hl hb]
      simp [Rat.mul_comm]
  rw [he,badCharge,majorPrice,large]
  cases hb : H.bufferAt d q.p with
  | true => simp [Rat.le_refl]
  | false =>
    simp only [Bool.not_false,Bool.true_and,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte]
    split
    · exact Rat.le_refl
    · rw [Rat.zero_mul]
      exact Rat.mul_nonneg (Rat.le_of_lt (h.coarse.member q hq).2.2.pos) (h.trouble_nn hm q)
end Placed
end Instance.TrailSystem
end ConstrainedForest
