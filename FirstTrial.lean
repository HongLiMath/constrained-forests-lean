import FirstEligibility
/-! The simultaneous provisional book, row tests and distribution used in the first trial. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n)

def firstStage := Strata.splice H.P (H.book d) (H.firstPlan d M)
def firstRows := (H.firstStage d M).flatMap (H.pairPass d M)
def firstRegions := H.trialBook (H.book d) (H.firstActive d M) (H.firstPlan d M)
def firstFlags := later (H.book d) (H.firstActive d M) (H.firstPlan d M)
def firstOffers := H.labelled d M q (H.firstGraph d M q) (firstPower 14) N
def firstSources := H.fillSources d M (H.firstFlags d M) N firstSlack (H.firstOffers d M N)
def firstUndo := flagged (H.firstRegions d M) (H.firstSources d M N) (firstPower 15)
  (H.firstActive d M) (H.firstPlan d M) q
def firstSurvives := H.firstActive d M q.top && !(H.firstUndo d M N q)
def firstFinal := if H.firstSurvives d M N q then H.compactFirst d M q else [q]

variable {H d M N q} {L : Book I.n} {A B : I.Cut} {r : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem active_layout (hq : q ∈ H.book d) (ha : H.firstActive d M q.top=true) :
    Layout (fun A => A ∈ q.kids) (fun r => r.p=q.p ∧ H.FirstNode d M r)
      q.top (H.firstPlan d M q) := by
  rw [firstPlan,if_pos ha]
  obtain ⟨hs,hl,_⟩ := h.coarse.member _ hq
  have hh := h.first_participants hm
  exact h.first_layout hm hl hs (h.first_size hq ha) (hh.top _ hq ha) (hh.children _ hq ha)

theorem first_trial : H.TrialPlan d M (H.book d) (H.firstActive d M) firstSlack (H.firstPlan d M) := by
  have hh : ∀ q, H.firstActive d M q.top = false → H.firstPlan d M q=[q] :=
    fun _ ha => by rw [firstPlan]; simp [ha]
  refine ⟨⟨h.coarse,?_⟩,fun _ _ ha => hh _ ha,h.first_participants hm⟩
  intro q hq
  cases ha : H.firstActive d M q.top with
  | true => exact (h.active_layout hm hq ha).change (fun _ _ ht => ht.1)
  | false => rw [hh _ ha]; exact Refinement.keep (h.coarse.member _ hq).2.1
end Placed

theorem first_threshold {z : Rat} (hz : χ+z ≤ firstSlack) :
    22*firstPower 6+z < firstPower 5 :=
  (show ∀ a b c d x z : Rat, 0 < x → x+z ≤ d → d ≤ b → 0 < b → 100*b ≤ a →
    c=b → 22*c+z < a by intros; grind)
    _ _ _ _ _ _ chi_pos hz (fp_anti (show 6 ≤ 100 by decide)) (fp_pos _) (fp_bound (by decide)) rfl
end ConstrainedForest.Instance.TrailSystem
