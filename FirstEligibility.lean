import FirstAllowances
/-! The participant test is applied to actual initial records and is then indexed by the parent mask. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n)

def tagged (L : Book I.n) (f : Branch I.n → Bool) (A : I.Cut) :=
  L.any fun r => decide (r.top=A) && f r
def eligibleFirst :=
  !(H.bufferAt d q.p) && !(H.large d q) && decide (q.top ≠ H.P) &&
    decide (Strata.income (H.market d M) q+Strata.excess (H.market d M) q.top ≤ firstSlack)
def firstActive := tagged (H.book d) (H.eligibleFirst d M)
def firstPlan := if H.firstActive d M q.top then H.preliminary d M q else [q]

variable {H d M N q} {L : Book I.n} {A B : I.Cut} {r : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

theorem tagged_eq {f : Branch I.n → Bool} (hc : H.Coarse d L) (hq : q ∈ L) :
    tagged L f q.top = f q := by
  apply Bool.eq_iff_iff.mpr
  simp only [tagged,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨r,hr,he,hh⟩
    rwa [hc.top_inj hq hr he] at hh
  · exact fun hh => ⟨q,hq,rfl,hh⟩
theorem Priced.first_iff (h : H.Priced d) (hq : q ∈ H.book d) :
    H.firstActive d M q.top=true ↔
      H.bufferAt d q.p=false ∧ H.large d q=false ∧ q.top ≠ H.P ∧
      Strata.income (H.market d M) q+Strata.excess (H.market d M) q.top ≤ firstSlack := by
  rw [firstActive,tagged_eq h.coarse hq]
  simp [eligibleFirst,and_assoc]

theorem Priced.first_size (h : H.Priced d) (hq : q ∈ H.book d)
    (ha : H.firstActive d M q.top=true) : q.kids.length ≤ arityLimit := by
  obtain ⟨hb,hl,_⟩ := (h.first_iff hq).mp ha
  simp [large,hb] at hl
  omega

theorem Placed.first_participants (h : H.Placed d y) (hm : H.Ready M) :
    H.Participants d M (H.book d) (H.firstActive d M) firstSlack := by
  refine ⟨fun _ hq ha => ((h.first_iff hq).mp ha).1,
    fun _ hq ha => ((h.first_iff hq).mp ha).2.2.1,?_,?_⟩
  · intro q hq ha
    obtain ⟨hs,hl,_⟩ := h.coarse.member _ hq
    exact (show ∀ a b z : Rat, 0 ≤ a → a+b ≤ z → b ≤ z by intros; grind)
      _ _ _ (income_nn (h.market_ok hm) hs hl) ((h.first_iff hq).mp ha).2.2.2
  · intro q hq ha A hA
    obtain ⟨hs,hl,_⟩ := h.coarse.member _ hq
    have h1 := excess_nn (h.market_ok hm) hs hl.nonempty
    have h2 := rs_ge (f:=Strata.excess (H.market d M))
      (fun _ hh => excess_nn (h.market_ok hm) (sub_trans (hl.below _ hh) hs) (hl.live _ hh)) hA
    exact Rat.le_trans h2 ((show ∀ a b z : Rat, 0 ≤ b → a+b ≤ z → a ≤ z by intros; grind)
      _ _ _ h1 ((h.first_iff hq).mp ha).2.2.2)
end ConstrainedForest.Instance.TrailSystem
