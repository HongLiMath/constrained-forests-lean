import MissingBudget
/-! Disjointly combine the large and small plans. A new top participates automatically. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (D : PairSolver I) (N : Decomposer (Link I)) (q r : Branch I.n)

def mix := H.combined d M D (H.firstFinal d M N)
def mixed := H.combinedBook d M D (H.firstFinal d M N)
def secondActive (A : I.Cut) := !tagged (H.book d) (fun q => !H.firstSurvives d M N q) A
def waiting (a : I.Cut → Bool) := if a q.top then 0 else q.weight

variable {H d M D N q r} {L : Book I.n} {A B : I.Cut} {v : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
    (hd : Matching.Edmonds D)
include h hi ht hn hd

theorem mixed_pass : Refining (H.coarseBott d) H.P (H.book d) (H.mix d M D N) :=
  h.placed.combined_pass h.ready hd (h.first_local hi ht hn)

theorem mixed_input : H.TrialInput d M s (H.mixed d M D N) W C F κ :=
  h.stable_input hi hd (h.first_local hi ht hn)

theorem mixed_flag (hq : q ∈ H.book d) (hr : r ∈ H.mix d M D N q) :
    H.secondActive d M N r.top = (decide (r.top ≠ q.top) || H.firstSurvives d M N q) := by
  by_cases he : r.top=q.top
  · rw [secondActive,he,tagged_eq h.placed.coarse hq]
    simp
  · rw [secondActive]
    have hv := h.mixed_pass hi ht hn hd
    have hx : tagged (H.book d) (fun q => !H.firstSurvives d M N q) r.top=false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      simp only [tagged,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff] at hc
      obtain ⟨v,hv',he',_⟩ := hc
      obtain ⟨t,R,hh,hs,_⟩ := (hv.atNode _ hv').top (hv.before.member _ hv').2.1
      have hm : t ∈ H.mix d M D N v := by rw [hh]; exact List.mem_cons_self
      have : v=q := hv.owner hv' hq hm hr (hs.trans he')
      exact he (he'.symm.trans (congrArg Branch.top this))
    simp [hx,he]

end Arena
end ConstrainedForest.Instance.TrailSystem
