import UnmatchedBudget
/-! Every endpoint of a matched pair has a cheap exit outside
the pair. This uses the cut lower bound on the two-child union. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal Off
variable {α : Type} {xs : List α} {a b : α}
theorem Subfamily.pair (ha : a ∈ xs) (hb : b ∈ xs) (hn : a ≠ b) :
    Subfamily xs [a,b] := by
  refine ⟨by simp [hn],?_⟩
  intro i hi
  simp at hi
  rcases hi with rfl|rfl <;> assumption

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {y : I.Point}
    {q : Branch I.n} {A C : I.Cut} {xs : List (Link I)} {e : Link I}
theorem cheap_local (he : e ∈ H.cheapLocal d M q) : e.localAt q = true :=
  (List.mem_filter.mp (List.mem_filter.mp he).1).2

theorem cheap_allowed (hb : H.large d q = true) (he : e ∈ H.cheapLocal d M q) :
    e ∈ H.allowed d M q := by
  rw [allowed,if_pos hb]
  exact List.mem_append.mpr (.inr he)

theorem pair_hit (hl : q.Legal) (ha : A ∈ q.kids) (hc : C ∈ q.kids) (hd : A ≠ C) :
    e.localAt (q.restrictTo [A,C]) = true ↔ e.across A = true ∧ e.across C = true := by
  rw [← unmarked_internal hl (Subfamily.pair ha hc hd) (Nat.le_refl 2)]
  simp only [Matching.ends,rs_cons,rs_nil,edgeHit]
  cases e.across A <;> cases e.across C <;> decide +kernel

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
include h hm hq
theorem mutual_capacity (ha : A ∈ H.unmarked d M xs q) (hc : C ∈ H.unmarked d M xs q)
    (hd : A ≠ C) :
    Strata.load (H.market d M) (q.restrictTo [A,C]) ≤ 1+ν := by
  have he := h.group_bound hm hq (Subfamily.pair ha hc hd) (Nat.le_refl 2)
  rw [show (([A,C].length:Nat):Rat)=2 from rfl] at he
  exact (show ∀ a b : Rat, 2*a ≤ (2-1)*(2+2*b) → a ≤ 1+b by intros; grind) _ _ he

theorem outside_neighbor (ha : A ∈ H.unmarked d M xs q) (hc : C ∈ H.unmarked d M xs q)
    (hd : A ≠ C) :
    ∃ e ∈ H.cheapLocal d M q, e.across A = true ∧ e.across C = false := by
  apply Classical.byContradiction
  intro hn
  have hl := (h.coarse.member q hq).2.1
  let r := q.restrictTo [A,C]
  have he : H.cheapDegree d M q A ≤ Strata.load (H.market d M) r := by
    let f := fun i : Link I => i.rate H * ind (i.localAt r)
    have hu : Nonnegative (H.inventory d M) f :=
      fun _ hi => Rat.mul_nonneg (rate_nn h hm hi) (ind_nonneg _)
    have hv : Nonnegative (H.localList d M q) f := fun _ hi => hu _ (List.mem_filter.mp hi).1
    rw [Strata.load,← H.spend_eval]
    apply Rat.le_trans _ (Rat.le_trans (rs_restrict (H.cheap d q) hv)
      (rs_restrict (fun e => e.localAt q) hu))
    apply rs_mono
    intro i hi
    apply Rat.mul_le_mul_of_nonneg_left _ (h.cheap_nn hm q _ hi)
    apply ind_mono
    intro hh
    exact (pair_hit hl (unmarked_iff.mp ha).1 (unmarked_iff.mp hc).1 hd).mpr
      ⟨hh,by cases h0 : i.across C with
           | true => rfl
           | false => exact False.elim (hn ⟨i,hi,hh,h0⟩)⟩
  exact (show ∀ a : Rat, 100*a ≤ 1 → 2-a ≤ 1+a → False by intros; grind) _ nu_small
    (Rat.le_trans (h.unmarked_floor hm hq ha) (Rat.le_trans he (h.mutual_capacity hm hq ha hc hd)))
end Placed
end Instance.TrailSystem
end ConstrainedForest
