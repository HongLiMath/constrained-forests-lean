import ParentSlot
/-! At a participant's chosen stable level, every nonbinary survivor is a small top below an inactive parent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondRound
variable (z : H.SecondRound d M L a N j s W C F)
include z

theorem undo_child (hq : q ∈ L) (ha : a q.top=true) (hr : r ∈ H.secondPlan d M a j q)
    (hs : levelStable (H.bar d M) heightAt q j=true)
    (hv : v ∈ L) (hb : a v.top=true) (hu : u ∈ H.secondPlan d M a j v)
    (ht : levelStable (H.bar d M) heightAt v j=true)
    (he : r.top ∈ u.kids) (hk : 3 ≤ r.kids.length) :
    H.secondUndo d M L a N j q=true := by
  exact flag_iff.mpr ⟨ha,r,hr,z.pass.paid_parent z.arena.placed z.arena.ready z.index z.rates
    (z.enabled hq ha hr).2 (z.enabled hv hb hu).2 he
    (z.choice hq ha hr hs) (z.choice hv hb hu ht) hk⟩

theorem surviving_top (hq : q ∈ L) (ha : a q.top=true)
    (hr : r ∈ H.secondPlan d M a j q) (hs : inSync L a (H.bar d M) q j=true)
    (hn : H.secondUndo d M L a N j q=false) (hk : 3 ≤ r.kids.length) :
    r.top=q.top ∧ r.kids.length ≤ 5 ∧ ∃ v ∈ L, a v.top=false ∧ q.top ∈ v.kids := by
  obtain ⟨h1,h2⟩ := inSync_iff.mp hs
  have hx : H.secondUndo d M L a N j q ≠ true := by simp [hn]
  have he : r.top=q.top := by
    apply Decidable.byContradiction
    intro he
    obtain ⟨u,hu,he'⟩ := (z.pass.pass.atNode _ hq).has_parent hr he
    exact hx (z.undo_child hq ha hr h1 hq ha hu h1 he' hk)
  have hm : ¬6 ≤ r.kids.length := fun hm => hx (z.six hq ha hr h1 hm)
  obtain ⟨v,hv,hb⟩ := z.start.history.has_parent hq (z.start.eligible.below _ hq ha)
  refine ⟨he,by omega,v,hv,?_,hb⟩
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨u,hu,hu'⟩ := (z.pass.pass.atNode _ hv).child_slot
    (z.start.history.member _ hv).2.1 hb
  exact hx (z.undo_child hq ha hr h1 hv ht hu (h2 v hv ht hb) (he.symm ▸ hu') hk)

#print axioms surviving_top

end SecondRound
end ConstrainedForest.Instance.TrailSystem
