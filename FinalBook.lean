import ActiveParent
/-! Assemble the chosen local refinements. Ordinary nodes are precisely the retained binaries. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def finalBook := Strata.splice H.P L (H.secondFinal d M L a N)
def isOrdinary (A : I.Cut) := L.any fun q =>
  H.secondKeep d M L a N q && (H.secondFinal d M L a N q).any
    fun r => decide (r.top=A) && decide (r.kids.length=2)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondPass
variable (z : H.SecondPass d M L a N s W C F)
include z

theorem final_pass : Refining (H.coarseBott d) H.P L (H.secondFinal d M L a N) := by
  refine ⟨z.start.history,?_⟩
  intro q hq
  rw [secondFinal]
  split
  · exact ((z.start.plan _).pass.atNode _ hq)
  · exact Refinement.keep (z.start.history.member _ hq).2.1

theorem ordinary_flag (hq : q ∈ L) (hr : r ∈ H.secondFinal d M L a N q) :
    H.isOrdinary d M L a N r.top =
      (H.secondKeep d M L a N q && decide (r.kids.length=2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isOrdinary,List.any_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  constructor
  · rintro ⟨v,hv,hk,u,hu,he,hn⟩
    have hvq := z.final_pass.owner hv hq hu hr he
    subst v
    have hur := (z.final_pass.atNode _ hq).top_inj hr hu he
    subst u
    exact ⟨hk,hn⟩
  · rintro ⟨hk,hn⟩
    exact ⟨q,hq,hk,r,hr,rfl,hn⟩

theorem kept_node (hq : q ∈ L) (hk : H.secondKeep d M L a N q=true)
    (hr : r ∈ H.secondFinal d M L a N q) :
    a q.top=true ∧ H.StableNode d M (H.indexAt d M L a q) r ∧
      (3 ≤ r.kids.length → r.top=q.top ∧ r.kids.length ≤ 5 ∧
        ∃ v ∈ L, a v.top=false ∧ q.top ∈ v.kids) := by
  rw [secondFinal,if_pos hk] at hr
  simp only [secondKeep,Bool.and_eq_true,Bool.not_eq_true'] at hk
  obtain ⟨hj,hs⟩ := z.start.choose hq hk.1
  have t := z.round _ hj
  exact ⟨hk.1,(t.choice hq hk.1 hr (inSync_iff.mp hs).1).toStableNode,
    t.surviving_top hq hk.1 hr hs hk.2⟩

end SecondPass
end ConstrainedForest.Instance.TrailSystem
