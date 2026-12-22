import PlanOwner
/-! Tracking participation, active records and the boundary of every temporary region. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (q : Branch I.n) (z : Rat)

variable {H d M L a q z} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {W C F w : Rat} {b : I.Cut → Bool}
    {D : Branch I.n → Book I.n}
namespace TrialPlan
variable (t : H.TrialPlan d M L a z D)
include t

theorem flag (hq : q ∈ L) (hr : r ∈ D q) : later L a D r.top = a q.top := by
  apply Bool.eq_iff_iff.mpr
  rw [later_iff]
  constructor
  · rintro ⟨v,hv,ha,w,hw,he⟩
    rw [t.pass.owner hv hq hw hr he] at ha
    exact ha
  · exact fun ha => ⟨q,hq,ha,r,hr,rfl⟩

theorem active_eq (ha : later L a D r.top = true) :
    r ∈ H.trialBook L a D ↔ r ∈ Strata.splice H.P L D :=
  History.unchanged t.pass.after ha

theorem keeps_active (hq : q ∈ L) (ha : a q.top = true) (hr : r ∈ D q) :
    r ∈ H.trialBook L a D :=
  (t.active_eq ((t.flag hq hr).trans ha)).mpr (t.pass.source.mpr ⟨q,hq,hr⟩)

theorem parent_child (hr : r ∈ Strata.splice H.P L D) (hp : later L a D r.top = true)
    (ha : A ∈ r.kids) (hi : later L a D A = false) :
    ∃ q ∈ L, a q.top = true ∧ A ∈ q.kids := by
  obtain ⟨q,hq,hv⟩ := t.pass.source.mp hr
  have hf := (t.flag hq hv).symm.trans hp
  obtain ⟨U,hu,hx⟩ := (t.pass.atNode _ hq).child_tree hv ha
  rcases hu.head_or_tip with he|⟨v,hw,he⟩
  · exact ⟨q,hq,hf,he⟩
  · have hb := later_iff.mpr ⟨q,hq,hf,v,hx _ hw,he⟩
    exact False.elim (Bool.noConfusion (hi.symm.trans hb))

theorem region_degree (ht : H.TrialInput d M s L W C F z)
    (hr : r ∈ H.trialBook L a D) (hi : later L a D r.top = false) :
    Strata.excess (H.market d M) r.top ≤ z := by
  obtain ⟨v,_,hb,hv⟩ := in_squash.mp hr
  have hh : r.top = v.top := by rw [hv]; rfl
  rw [← hh] at hb
  rcases border_iff.mp hb with he|he|⟨g,hg,hp,ha⟩
  · rw [he,H.market_excess]
    exact ht.root
  · exact False.elim (Bool.noConfusion (hi.symm.trans he))
  · obtain ⟨q,hq,hf,hc⟩ := t.parent_child hg hp ha hi
    exact t.start.children q hq hf _ hc

end TrialPlan
end ConstrainedForest.Instance.TrailSystem
