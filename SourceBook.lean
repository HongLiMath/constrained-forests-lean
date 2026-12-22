import AssembleRounds
/-! Combine adjacent suppressed mergers. The identity trial recovers the binary sources unchanged. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def sourceSlack := 8*ξ
def sourceFlag := later L a (fun q => [q])
def sourceBook := H.trialBook L a (fun q => [q])
def sourceLaw := if sourceFlag L a q.top then H.proportional d M q else H.pack d M N q sourceSlack
def draws := (H.sourceLaw d M L a N q).push Draw.plain

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g

theorem plan : H.TrialPlan d M L a sourceSlack (fun q => [q]) := by
  have hx : ξ ≤ sourceSlack :=
    (show ∀ x : Rat, 0 < x → x ≤ 8*x by intros;grind) _ xi_pos
  exact TrialPlan.id g.history ⟨g.ordinary.regular,g.ordinary.below,
    fun _ hq ha => Rat.le_trans (g.ordinary.top _ hq ha) hx,
    fun _ hq ha _ hc => Rat.le_trans (g.ordinary.children _ hq ha _ hc) hx⟩

theorem source_eq : H.sourceBook L a = regions H.P L (sourceFlag L a) := by
  have hs : Strata.splice H.P L (fun q => [q])=L := by
    apply g.history.rebuilt
    intro f
    rw [rs_flat]
    exact rs_congr fun _ _ => by simp
  rw [sourceBook,trialBook,hs];rfl

theorem flag (hq : q ∈ L) : sourceFlag L a q.top=a q.top :=
  g.plan.flag hq List.mem_cons_self

theorem present (hq : q ∈ L) (ha : a q.top=true) : q ∈ H.sourceBook L a :=
  g.plan.keeps_active hq ha List.mem_cons_self

theorem active (hq : q ∈ H.sourceBook L a) (ha : sourceFlag L a q.top=true) :
    q ∈ L ∧ a q.top=true := by
  rw [g.source_eq] at hq
  have hh := (History.unchanged g.history ha).mp hq
  exact ⟨hh,(g.flag hh).symm.trans ha⟩

theorem source_binary (hq : q ∈ H.sourceBook L a) (ha : sourceFlag L a q.top=true) :
    q.k=2 := by
  obtain ⟨hm,hv⟩ := g.active hq ha
  rw [Branch.k,g.binary _ hm hv];rfl

end Prepared
end ConstrainedForest.Instance.TrailSystem
