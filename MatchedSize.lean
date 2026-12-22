import MatchingDeficit
/-! Lower bound on cheap degree before deleting marked neighbors
and the resulting unmatched count for the chosen matching. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def exclusions := q.kids.filter (H.blocked d M xs q)
def unmatched := q.k - 2*((H.pairing d M xs q N).length:Rat)
variable {H d M xs q N} {A : I.Cut} {e : Link I} {y : I.Point}
theorem ends_split (xs : List (Link I)) (hl : q.Legal) (he : e ∈ H.cheapLocal d M q) :
    Matching.ends (H.unmarked d M xs q) edgeHit e +
      Matching.ends (H.exclusions d M xs q) edgeHit e = 2 := by
  have ht := local_incidence hl (List.mem_filter.mp (List.mem_filter.mp he).1).2
  rw [rs_parts _ (H.blocked d M xs q),Rat.add_comm] at ht
  exact ht

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem excluded_degree (q : Branch I.n) (xs : List (Link I)) :
    rs (H.exclusions d M xs q) (H.cheapDegree d M q) ≤ H.blockDegree d M xs q := by
  rw [exclusions,rs_filter]
  exact rs_mono fun _ _ => Rat.mul_le_mul_of_nonneg_left (h.cheap_degree_le hm q _) (ind_nonneg _)

variable (hq : q ∈ H.book d)
include hq
theorem unmarked_floor (ha : A ∈ H.unmarked d M xs q) : 2-ν ≤ H.cheapDegree d M q A :=
  (show ∀ D x v : Rat, 0 ≤ D-2 → D-x ≤ v → 2-v ≤ x by intros; grind) _ _ _
    (h.kid_nonneg hm hq (unmarked_iff.mp ha).1) (eligible_properties ha).2.2.2.2

theorem unmarked_total (xs : List (Link I)) :
    ((H.unmarked d M xs q).length:Rat)*(2-ν) ≤
      2*rs (H.matchable d M xs q) (Link.rate H) + H.blockDegree d M xs q := by
  have hl := (h.coarse.member _ hq).2.1
  have h1 : rs (H.unmarked d M xs q) (fun _ => 2-ν) ≤
      rs (H.unmarked d M xs q) (H.cheapDegree d M q) :=
    rs_mono fun _ ha => h.unmarked_floor hm hq ha
  rw [rs_const] at h1
  exact Rat.le_trans h1 (Rat.le_trans (Matching.lost_degree (h.cheap_nn hm q)
    (fun _ he => ends_split xs hl he)) (price_add Rat.le_refl (h.excluded_degree hm q xs)))

theorem unmatched_local (hn : Matching.Edmonds N) (xs : List (Link I)) :
    H.unmatched d M xs q N ≤ H.blockCount d M xs q +
      3/2*ν*q.k + H.blockDegree d M xs q / 2 := by
  obtain ⟨ht,hc⟩ := h.matching_spec hm hq hn xs
  exact unmatched_arith nu_pos (rs_nonneg fun _ _ => ind_nonneg _)
    (H.unmarked_size d M xs q) (ht.count (fun _ hi => (matchable_iff.mp hi).2))
    (h.unmarked_total hm hq xs) hc
end Placed
end ConstrainedForest.Instance.TrailSystem
