import StableNode
/-! At every level use labelled draws on nodes with no weak cut, ordinary draws elsewhere. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def secondOffers :=
  if (weakSet (H.bar d M) (heightAt (j+1)) q.kids).isNone then
    H.labelled d M q (H.secondGraph d M j q) (secondPower 8) N
  else H.usual d M q N (heightAt j)
def secondSources := H.fillSources d M (H.secondFlags d M L a j) N κ (H.secondOffers d M N j)
def secondUndo := flagged (H.secondRegions d M L a j) (H.secondSources d M L a N j)
  (secondPower 20) a (H.secondPlan d M a j) q
def secondCost := rs (H.discounted d (H.secondRegions d M L a j) (H.secondSources d M L a N j))
  (Link.length H d)

structure SecondRound (s : I.Site) (W C F : Rat) : Prop where
  arena : H.Arena d M s
  start : H.SmallStart d M L a
  input : H.TrialInput d M s L W C F κ
  index : j < 48
  tested : I.Tested s.y (H.secondRows d M L a j)
  recovery : ConvexRecovery N

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondRound
variable (z : H.SecondRound d M L a N j s W C F)
include z

theorem pass : H.TrialPlan d M L a κ (H.secondPlan d M a j) := z.start.plan j
theorem after : H.Coarse d (H.secondStage d M L a j) := z.pass.pass.after
theorem source (hq : q ∈ L) (hr : r ∈ H.secondPlan d M a j q) :
    r ∈ H.secondStage d M L a j := z.pass.pass.source.mpr ⟨q,hq,hr⟩

theorem second_funded (hq : q ∈ L) (ha : a q.top=true) (hr : r ∈ H.secondPlan d M a j q)
    (hw : weakSet (H.bar d M) (heightAt (j+1)) r.kids=none) :
    H.StableNode d M j r ∧ H.Funded d M r (H.secondGraph d M j r) (secondCut j)
      (secondPower 8) (secondRate j) := by
  have h := z.arena
  have hx := z.source hq hr
  obtain ⟨hs,hl,_⟩ := z.after.member _ hx
  have hc := z.start.cap hq ha hr
  have hh := h.placed.stable_node h.ready z.index hl hs hc hw
  have hf : H.bufferAt d r.p=false := by rw [hc.price]; exact z.start.eligible.regular _ hq ha
  have hy : I.Tested s.y (H.pairPass d M r) :=
    z.tested.sub fun _ he => List.mem_flatMap.mpr ⟨_,hx,he⟩
  have hu := h.placed.supply h.ready z.after hx (height_dust j).2.2
  refine ⟨hh,hu.reserve h.placed h.ready hh.sparse.connected ?_ hh.density hs (second_scale j)⟩
  exact h.enabling z.after hx hf hy (height_bounds j).2.1 hh.children
    (secondThreshold z.input.overhead)

end SecondRound
end ConstrainedForest.Instance.TrailSystem
