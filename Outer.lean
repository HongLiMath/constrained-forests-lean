import Separation
import Pruning
/-! The outer algorithm specialized to the three concrete row types.
There is no projection, feasibility-test or budget-search assumption here.
The reduction exposes the remaining contraction/rounding problem. -/
set_option autoImplicit false
namespace ConstrainedForest

theorem Expansion.cheaper {g p old c : Rat} (h : Expansion g p old)
    (hc : 0 ≤ c) (hle : c ≤ old) : Expansion g p c := by
  cases h with
  | done p hp =>
    have hz : c = 0 := by grind
    rw [hz]
    exact .done p hp
  | step p next cost outer inside paid s drop data child bill merge =>
    exact .step p next c outer inside paid s drop data child bill (Rat.le_trans hle merge)

namespace Instance
variable (I : Instance)
abbrev Rounder := I.Point → Sum I.Edges I.Row

/-- A relational target for the proof of the graph algorithm. This is
not an axiom. It is a premise of the reduction below. -/
def Rounds (g : Rat) (alg : I.Rounder) : Prop :=
  ∀ x, I.inBox x → 1 ≤ (I.N:Rat)*(g*g) →
    match alg x with
    | .inl F => I.feasible F ∧ Expansion g (I.weight (I.gridPoint x)) (I.cost F)
    | .inr r => I.PaperRow r ∧ r.violated x

def candidate (seed : I.Forest) (F : I.Edges) : I.Forest :=
  (I.checked F).getD seed

theorem candidate_cost (seed : I.Forest) (F : I.Edges) (hf : I.feasible F) :
    (I.candidate seed F).value ≤ I.cost F := by
  unfold candidate
  cases h : I.checked F with
  | none => exact False.elim ((I.checked_iff F).mp h hf)
  | some a => exact I.checked_cost h

def nextPoint (g : Rat) (seed : I.Forest) (alg : I.Rounder)
    (b : Rat) (v : I.Point) : Sum I.Forest I.Point :=
  match alg (I.clipped g v) with
  | .inl F => .inl (I.candidate seed F)
  | .inr r => .inr (r.update b g v)

def routine (g : Rat) (seed : I.Forest) (alg : I.Rounder) : I.Routine where
  seed := seed
  State := I.Point
  start := fun _ _ => 0
  step := I.nextPoint g seed alg

def analysis (g : Rat) (seed : I.Forest) (alg : I.Rounder) :
    (I.routine g seed alg).Analysis where
  inside := I.inside
  dist v F := I.distSq v (I.integral F)
  point := id

theorem derive_step {g : Rat} (hg : 0 < g) (seed : I.Forest)
    {alg : I.Rounder} (ok : I.Rounds g alg) :
    (I.routine g seed alg).StepSpec (I.analysis g seed alg) g := by
  constructor
  · intro b F _ hc
    exact ⟨I.zero_inside (Rat.le_trans (I.cost_nonneg F) hc),I.zero_dist F⟩
  · intro _ s F _ _ _
    exact I.dist_nonneg s (I.integral F)
  · intro b s h
    change I.inside b s at h
    exact ⟨fun e => (h.1 e).1,h.2⟩
  · intro b s H gate h he
    change I.inside b s at h
    change I.nextPoint g seed alg b s = Sum.inl H at he
    have ha := ok _ (I.clipped_inside hg h) gate
    unfold nextPoint at he
    cases hout : alg (I.clipped g s) with
    | inr r => rw [hout] at he; contradiction
    | inl F =>
      rw [hout] at he ha
      cases he
      have hf : I.feasible F := ha.1
      have ht : Expansion g (I.weight (I.gridPoint (I.clipped g s))) (I.cost F) := ha.2
      exact ht.cheaper (I.cost_nonneg (I.candidate seed F).edges) (I.candidate_cost seed F hf)
  · intro b s t F gate h hf hc he
    change I.inside b s at h
    change I.nextPoint g seed alg b s = Sum.inr t at he
    have ha := ok _ (I.clipped_inside hg h) gate
    unfold nextPoint at he
    cases hout : alg (I.clipped g s) with
    | inl H => rw [hout] at he; contradiction
    | inr r =>
      rw [hout] at he ha
      cases he
      have hr : I.PaperRow r := ha.1
      exact r.rejection hf hc h.1 (I.paper_valid hr) ha.2

def seedGW (seed : I.Forest) : Prop :=
  seed.value = 0 ∨ (0 < (I.terminals:Rat) ∧ ∀ F, I.feasible F →
    (I.terminals:Rat)*seed.value ≤ (2*(I.terminals:Rat)-2)*I.cost F)

def solve (seed : I.Forest) (alg : I.Rounder) : I.Forest :=
  I.output (I.routine gain seed alg).methods gain

theorem reduce_to_rounding (seed : I.Forest) (alg : I.Rounder)
    (gw : I.seedGW seed) (ok : I.Rounds gain alg) :
    I.feasible (I.solve seed alg).edges ∧ I.acyclic (I.solve seed alg).edges ∧
    (∀ F, I.feasible F → (I.solve seed alg).value ≤ (2-halfPow (10^39))*I.cost F) ∧
    (I.routine gain seed alg).calls gain ≤ 21307*I.N*I.N*I.N*I.N :=
  (I.routine gain seed alg).main gw (I.derive_step gain_bounds.1 seed ok)

end Instance
end ConstrainedForest
#print axioms ConstrainedForest.Instance.reduce_to_rounding
