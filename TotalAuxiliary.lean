import OwnedSpending
/-! Sum auxiliary charges over the actual hierarchy. The three
payments are the excess length, external entries and conflicts. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Off Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
def bigCount := rs (H.book d) (H.majorPrice d)
def bigDegree := rs (H.book d) (fun q => H.majorPrice d q * Strata.degree (H.market d M) q.top)
def auxTotal := rs (H.book d) (H.auxMass d M)
def treeTotal := rs (H.book d) (H.auxCost d M)
def topExcess := rs (H.book d) (fun q => q.p * Strata.excess (H.market d M) q.top)

theorem entry_spend : H.spend d M (H.entryFee d) = H.bigDegree d M := by
  rw [spend]
  simp only [entryFee,← rs_smul]
  rw [rs_swap (H.inventory d M) (H.book d)
    (fun e q => e.rate H * (H.majorPrice d q * ind (e.enters q)))]
  apply rs_congr
  intro q _
  rw [Strata.degree,← H.spend_eval,spend,← rs_smul]
  apply rs_congr
  intro e _
  simp only [Link.enters]
  grind

variable {H d M} {q : Branch I.n} {y : I.Point}
theorem aux_debit (hq : q ∈ H.book d) (h : H.Priced d) (M : Engine I) :
    H.auxMass d M q = H.localSpend d M q (Link.extraCost H d) +
      H.localSpend d M q (H.entryFee d) + H.localSpend d M q (H.conflictFee d q) := by
  rw [← localSpend_add,← localSpend_add]
  apply rs_congr
  intro e he
  simp only [auxFee,ordinary_local he,Bool.false_eq_true,↓reduceIte,
    Link.extraCost,(local_fee h.coarse hq (List.mem_filter.mp he).2).2]

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem aux_mass_bound :
    H.auxTotal d M ≤ H.Jex d M + H.bigDegree d M + H.badTotal d M (H.book d) := by
  rw [auxTotal,rs_congr (fun q hq => aux_debit hq h.toPriced M),rs_add,rs_add,← entry_spend]
  exact price_add (price_add (h.owned_bound hm h.coarse (fun e _ => e.extra_nn H d))
    (h.owned_bound hm h.coarse (fun e _ => h.entryFee_nn e)))
    (rs_mono (fun _ hq => h.conflict_bound hm hq))

theorem total_tree_bound :
    H.treeTotal d M ≤ H.auxTotal d M + H.topExcess d M := by
  rw [auxTotal,topExcess,← rs_add]
  exact rs_mono fun _ hq => h.aux_local hm hq

theorem top_nonneg (hq : q ∈ H.book d) : 0 ≤ Strata.excess (H.market d M) q.top :=
  excess_nn (h.market_ok hm) (h.coarse.member q hq).1 (h.coarse.member q hq).2.1.nonempty

theorem excess_account : 0 ≤ H.topExcess d M ∧ H.topExcess d M ≤ H.initError d M := by
  constructor
  · exact rs_nonneg fun _ hq => Rat.mul_nonneg
      (Rat.le_of_lt (h.coarse.member _ hq).2.2.pos) (h.top_nonneg hm hq)
  · apply rs_mono
    intro q hq
    obtain ⟨hs,hl,hr⟩ := h.coarse.member q hq
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt hr.pos)
    have hn := income_nn (h.market_ok hm) hs hl
    exact (show ∀ x z : Rat, 0 ≤ z → x ≤ z+x by intros; grind) _ _ hn
end Placed
end ConstrainedForest.Instance.TrailSystem
