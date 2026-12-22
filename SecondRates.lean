import SecondRound
/-! Every node satisfies the expected edge inequalities, including unstable nodes and temporary regions. -/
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

theorem rates : H.Rates d M (H.secondRegions d M L a j) (H.secondFlags d M L a j)
    κ (secondRate j) (H.secondSources d M L a N j) := by
  have h := z.arena
  apply z.pass.filled h.placed h.ready z.input z.recovery (Rat.le_of_lt kappa_pos)
    (le_lt (height_kappa j) (height_bounds j).1)
  intro q hq ha r hr
  rw [secondOffers]
  split
  next hx =>
    have he : weakSet (H.bar d M) (heightAt (j+1)) r.kids=none := by simpa using hx
    exact (z.second_funded hq ha hr he).2.tickets z.recovery
  next =>
    obtain ⟨hp,hl,_⟩ := z.after.member _ (z.source hq hr)
    exact Tickets.weaken h.placed h.ready
      (h.placed.usual_tickets h.ready hl hp z.recovery (height_nn _) (height_bounds j).1
        (surplus_upper (z.start.cap hq ha hr).parent))
      ((show ∀ x : Rat, 0 ≤ x → x ≤ 2*x by intros;grind) _ (height_nn _))

theorem enabled (hq : q ∈ L) (ha : a q.top=true) (hr : r ∈ H.secondPlan d M a j q) :
    H.secondFlags d M L a j r.top=true ∧ r ∈ H.secondRegions d M L a j :=
  ⟨(z.pass.flag hq hr).trans ha,z.pass.keeps_active hq ha hr⟩

theorem stable_draw (hq : q ∈ L) (ha : a q.top=true) (hr : r ∈ H.secondPlan d M a j q)
    (hs : levelStable (H.bar d M) heightAt q j=true) :
    H.secondSources d M L a N j r =
      H.labelled d M r (H.secondGraph d M j r) (secondPower 8) N := by
  rw [secondSources,fillSources,if_pos (z.enabled hq ha hr).1,secondOffers,
    z.start.weak hq ha hr hs]
  rfl

theorem stable_funded (hq : q ∈ L) (ha : a q.top=true) (hr : r ∈ H.secondPlan d M a j q)
    (hs : levelStable (H.bar d M) heightAt q j=true) :
    H.StableNode d M j r ∧ H.Funded d M r (H.secondGraph d M j r) (secondCut j)
      (secondPower 8) (secondRate j) :=
  z.second_funded hq ha hr (z.start.weak hq ha hr hs)

#print axioms rates

end SecondRound
end ConstrainedForest.Instance.TrailSystem
