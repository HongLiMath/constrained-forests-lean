import CellGrouping
/-! Contract the matching on all children, retaining every excluded
child as a singleton. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
abbrev Position (I : Instance) := List I.Cut
def positions := Matching.cells (H.pairing d M xs q N) q.kids edgeHit
def solitary := Matching.alone (H.pairing d M xs q N) q.kids edgeHit

variable {H d M xs q N} {A : I.Cut} {e : Link I} {y : I.Point}
theorem never_hit (hl : q.Legal) (he : e ∈ H.matchable d M xs q)
    (ha : A ∈ q.kids) (hb : H.blocked d M xs q A = true) : edgeHit e A = false := by
  have hm : A ∈ H.exclusions d M xs q := List.mem_filter.mpr ⟨ha,hb⟩
  obtain ⟨hc,ht⟩ := matchable_iff.mp he
  have hu := ends_split xs hl hc
  rw [ht] at hu
  have hv : ind (edgeHit e A) ≤ Matching.ends (H.exclusions d M xs q) edgeHit e :=
    rs_ge (f:=fun A => ind (edgeHit e A)) (fun _ _ => ind_nonneg _) hm
  apply Bool.eq_false_iff.mpr
  intro hh
  rw [hh,ind_true] at hv
  exact (show ∀ x : Rat, 2+x=2 → 1 ≤ x → False by intros; grind) _ hu hv

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N)
include h hm hq hn
theorem paired_cheap (he : e ∈ H.pairing d M xs q N) : e ∈ H.cheapLocal d M q :=
  (matchable_iff.mp ((h.matching_spec hm hq hn xs).1.edges _ he)).1

theorem paired_free (he : e ∈ H.pairing d M xs q N)
    (ha : A ∈ Matching.endsOf q.kids edgeHit e) : A ∈ H.unmarked d M xs q := by
  obtain ⟨ha',ht⟩ := Matching.mem_ends.mp ha
  refine unmarked_iff.mpr ⟨ha',Bool.eq_false_iff.mpr ?_⟩
  intro hb
  have hf := never_hit (h.coarse.member q hq).2.1
    ((h.matching_spec hm hq hn xs).1.edges _ he) ha' hb
  exact Bool.noConfusion (hf.symm.trans ht)

theorem matching_on (xs : List (Link I)) :
    Matching.On (H.pairing d M xs q N) q.kids edgeHit := by
  have hl := (h.coarse.member q hq).2.1
  have hi := (h.matching_spec hm hq hn xs).1
  refine ⟨hl.unique,hi.distinct,fun _ he => local_incidence hl
    (cheap_local (h.paired_cheap hm hq hn he)),?_⟩
  intro A ha
  cases hb : H.blocked d M xs q A with
  | false => exact hi.degree _ (unmarked_iff.mpr ⟨ha,hb⟩)
  | true =>
    rw [rs_eq_zero (fun _ he => by rw [never_hit hl (hi.edges _ he) ha hb]; rfl)]
    decide +kernel

theorem position_family (xs : List (Link I)) :
    Grouping q.kids (H.positions d M xs q N) := (h.matching_on hm hq hn xs).grouping
theorem solitary_count (xs : List (Link I)) :
    ((H.solitary d M xs q N).length:Rat) = H.unmatched d M xs q N :=
  (h.matching_on hm hq hn xs).unmatched_count

theorem fixed_child (xs : List (Link I)) :
    q.firstKid ∈ H.solitary d M xs q N := by
  have hl := (h.coarse.member q hq).2.1
  exact Matching.mem_alone.mpr ⟨hl.first_mem,fun _ he =>
    never_hit hl ((h.matching_spec hm hq hn xs).1.edges _ he) hl.first_mem
      (H.first_blocked d M xs q)⟩
end Placed
end ConstrainedForest.Instance.TrailSystem
