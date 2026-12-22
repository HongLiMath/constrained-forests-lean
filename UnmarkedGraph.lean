import ChildUnions
/-! The graph on unmarked children and the capacity of edges
internal to any subfamily. All parallel link occurrences are retained. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n)
def edgeHit (e : Link I) (A : I.Cut) := e.across A
def unmarked := q.kids.filter (fun A => !H.blocked d M xs q A)
def matchable := (H.cheapLocal d M q).filter
  fun e => decide (Matching.ends (H.unmarked d M xs q) edgeHit e = 2)
abbrev PairSolver (I : Instance) := Matcher (Link I) I.Cut
def pairing (N : PairSolver I) :=
  (N (H.matchable d M xs q) (H.unmarked d M xs q) edgeHit).take (H.cheapLocal d M q).length

variable {H d M xs q} {S : List I.Cut} {A : I.Cut} {e : Link I} {y : I.Point}
theorem unmarked_iff :
    A ∈ H.unmarked d M xs q ↔ A ∈ q.kids ∧ H.blocked d M xs q A = false := by
  simp [unmarked]

theorem unmarked_sub (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (xs : List (Link I))
    (hl : q.Legal) : Subfamily q.kids (H.unmarked d M xs q) :=
  Subfamily.filtered hl.unique _

theorem matchable_iff : e ∈ H.matchable d M xs q ↔
    e ∈ H.cheapLocal d M q ∧ Matching.ends (H.unmarked d M xs q) edgeHit e = 2 := by
  simp [matchable]

theorem eligible_properties (ha : A ∈ H.unmarked d M xs q) :
    attached xs q A = false ∧ H.atDear d M q A = false ∧ A ≠ q.firstKid ∧
      Strata.excess (H.market d M) A ≤ ν ∧ H.childLoss d M q A ≤ ν :=
  eligible_iff.mp (unmarked_iff.mp ha).2

theorem unmarked_size (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) :
    ((H.unmarked d M xs q).length:Rat) + H.blockCount d M xs q = q.k := by
  rw [unmarked,← rs_ind,blockCount,← rs_add,Branch.k,← Rat.mul_one (q.kids.length:Rat),← rs_const]
  apply rs_congr
  intro A _
  cases H.blocked d M xs q A <;> simp

theorem unmarked_internal (hl : q.Legal) (hy : Subfamily q.kids S) (hn : 2 ≤ S.length)
    (e : Link I) : Matching.ends S edgeHit e = 2 ↔ e.localAt (q.restrictTo S) = true :=
  (hl.restrict hy hn).internal_iff _ _

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
omit h hm in
theorem full_degree (A : I.Cut) :
    Matching.incidences (H.inventory d M) edgeHit (Link.rate H) A =
      Strata.degree (H.market d M) A := by
  rw [Strata.degree,← H.spend_eval]; rfl

theorem cheap_degree_le (q : Branch I.n) (A : I.Cut) :
    H.cheapDegree d M q A ≤ Strata.degree (H.market d M) A :=
  (show ∀ x y : Rat, 0 ≤ y-x → x ≤ y by intros; grind) _ _ (h.loss_positive hm q A)

theorem match_degree_le (q : Branch I.n) (xs : List (Link I)) (A : I.Cut) :
    Matching.incidences (H.matchable d M xs q) edgeHit (Link.rate H) A ≤ H.cheapDegree d M q A :=
  rs_restrict _ (fun _ hi => Rat.mul_nonneg (h.cheap_nn hm q _ hi) (ind_nonneg _))

theorem match_inside_le (hl : q.Legal) (hy : Subfamily q.kids S) (hn : 2 ≤ S.length)
    (xs : List (Link I)) : Matching.inside (H.matchable d M xs q) edgeHit (Link.rate H) S ≤
      Strata.load (H.market d M) (q.restrictTo S) := by
  let f := fun i : Link I => i.rate H * ind (decide (Matching.ends S edgeHit i = 2))
  have hc : Nonnegative (H.inventory d M) f :=
    fun i hi => Rat.mul_nonneg (rate_nn h hm hi) (ind_nonneg _)
  have hu : Nonnegative (H.localList d M q) f :=
    fun _ hi => hc _ (List.mem_filter.mp hi).1
  have ht : Nonnegative (H.cheapLocal d M q) f :=
    fun _ hi => hu _ (List.mem_filter.mp hi).1
  apply Rat.le_trans (rs_restrict _ ht)
  apply Rat.le_trans (rs_restrict _ hu)
  apply Rat.le_trans (rs_restrict (fun i => i.localAt q) hc)
  rw [Strata.load,← H.spend_eval]
  apply rs_mono
  intro i _
  have he : decide (Matching.ends S edgeHit i = 2) = i.localAt (q.restrictTo S) :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (unmarked_internal hl hy hn i))
  unfold f
  rw [he]
  exact Rat.le_refl
end Placed
end ConstrainedForest.Instance.TrailSystem
