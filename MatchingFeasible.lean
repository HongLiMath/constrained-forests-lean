import UnmarkedGraph
/-! The cheap matching vector satisfies every degree and blossom
inequality. In fact the subset estimate holds for all sizes at least two. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal BSet

theorem blossom_arith {a k D z x : Rat} (ha : 0 < a) (hk : 2 ≤ k)
    (hD : D ≤ k*(2+a)) (hz : 0 ≤ z-2) (he : 2*x = D-z) :
    2*x ≤ (k-1)*(2+2*a) := by
  have := Rat.mul_le_mul_of_nonneg_right hk (Rat.le_of_lt ha)
  grind

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {q : Branch I.n} {y : I.Point} {A : I.Cut} {xs : List (Link I)}
    {S : List I.Cut} {N : PairSolver I}
theorem degree_ceiling (ha : A ∈ H.unmarked d M xs q) :
    Strata.degree (H.market d M) A ≤ 2+ν :=
  (show ∀ x a : Rat, x-2 ≤ a → x ≤ 2+a by intros; grind) _ _
    (eligible_properties ha).2.2.2.1

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
include h hm hq

theorem group_bound (hy : Subfamily (H.unmarked d M xs q) S) (hn : 2 ≤ S.length) :
    2*Strata.load (H.market d M) (q.restrictTo S) ≤ ((S.length:Rat)-1)*(2+2*ν) := by
  obtain ⟨hs,hl,_⟩ := h.coarse.member q hq
  have ht := (H.unmarked_sub d M xs hl).trans hy
  have hu := hl.restrict ht hn
  have ha : sub (unite S) H.P :=
    unite_sub (fun _ hi => sub_trans (hl.below _ (ht.incl _ hi)) hs)
  have he := excess_nn (h.market_ok hm) ha hu.nonempty
  have hd : rs S (Strata.degree (H.market d M)) ≤ rs S (fun _ => 2+ν) :=
    rs_mono (fun _ hi => degree_ceiling (hy.incl _ hi))
  rw [rs_const] at hd
  exact blossom_arith nu_pos (by exact_mod_cast hn) hd he (hu.subset_degree _)

theorem fractional_matching (xs : List (Link I)) :
    Matching.Feasible (H.matchable d M xs q) (H.unmarked d M xs q) edgeHit
      (Link.rate H) (2+2*ν) := by
  refine ⟨(show ∀ a : Rat, 0 < a → 0 < 2+2*a by intros; grind) _ nu_pos,
    fun _ hi => h.cheap_nn hm q _ (matchable_iff.mp hi).1,?_,?_⟩
  · intro A ha
    exact Rat.le_trans (h.match_degree_le hm q xs A) (Rat.le_trans (h.cheap_degree_le hm q A)
      (Rat.le_trans (degree_ceiling ha)
        ((show ∀ a : Rat, 0 < a → 2+a ≤ 2+2*a by intros; grind) _ nu_pos)))
  · intro U hu hn _
    have hn' : 2 ≤ U.length := by omega
    have hl := (h.coarse.member q hq).2.1
    have he := h.match_inside_le hm hl ((H.unmarked_sub d M xs hl).trans hu) hn' xs
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left he (by decide +kernel))
      (h.group_bound hm hq hu hn')

theorem matching_spec (hn : Matching.Edmonds N) (xs : List (Link I)) :
    let m := H.pairing d M xs q N
    Matching.Integral (H.matchable d M xs q) (H.unmarked d M xs q) edgeHit m ∧
    rs (H.matchable d M xs q) (Link.rate H) ≤ (m.length:Rat)*(2+2*ν) := by
  obtain ⟨hi,ho⟩ := hn (H.matchable d M xs q) (H.unmarked d M xs q) edgeHit
    (H.unmarked_sub d M xs (h.coarse.member _ hq).2.1).unique
    (fun _ he => (matchable_iff.mp he).2)
  have hl := Nat.le_trans (length_included hi.distinct hi.edges)
    (show (H.matchable d M xs q).length ≤ (H.cheapLocal d M q).length from List.length_filter_le ..)
  let m := (N (H.matchable d M xs q) (H.unmarked d M xs q) edgeHit).take (H.cheapLocal d M q).length
  change Matching.Integral (H.matchable d M xs q) (H.unmarked d M xs q) edgeHit m ∧
    rs (H.matchable d M xs q) (Link.rate H) ≤ (m.length:Rat)*(2+2*ν)
  dsimp only [m]
  rw [List.take_of_length_le hl]
  exact ⟨hi,ho _ _ (h.fractional_matching hm hq xs)⟩
end Placed
end Instance.TrailSystem
end ConstrainedForest
