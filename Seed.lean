import Ordinary
import LocalCuts
/-! A computable initial forest with the terminal-sensitive GW guarantee.
The proof also handles isolated vertices and zero-cost instances. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def seed (h : I.feasible all) : I.Forest :=
  I.forestOf _ (I.growth_exists h).ordinary_spec.1

theorem seed_bound (h : I.feasible all) : I.seedGW (I.seed h) := by
  have g := I.growth_exists h
  let qs := (I.runGrowth all).1
  have hp : (I.seed h).value ≤ 2*I.growth qs-2*I.time qs :=
    Rat.le_trans (I.forestOf_cost g.ordinary_spec.1) g.ordinary_cost
  by_cases hz : qs = []
  · left
    have hlo : 0 ≤ (I.seed h).value := I.cost_nonneg _
    rw [hz] at hp
    change (I.seed h).value ≤ 2*(0:Rat)-2*(0:Rat) at hp
    grind
  · right
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil qs hz
    obtain ⟨_,h2,ht,_⟩ := g.event_props hq
    have hn : 2 ≤ (I.terminals:Rat) := Rat.le_trans h2 ht
    refine ⟨by grind,?_⟩
    intro F hf
    have hu : I.growth qs ≤ I.priceOf F I.price := g.dual_integral hf (fun _ _ => rfl)
    rw [I.price_actual] at hu
    have hc := Rat.mul_le_mul_of_nonneg_left hp (show 0 ≤ (I.terminals:Rat) by grind)
    have ht' : I.growth qs ≤ (I.terminals:Rat)*I.time qs := g.growth_bounds.2
    have hh := Rat.mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 2*(I.terminals:Rat)-2 by grind)
    apply Rat.le_trans _ hh
    grind

def byRegion (h : I.feasible all) (trees : CutTrees) (cuts : MinCutSolver)
    (base : RegionRule) : I.Forest :=
  I.solve (I.seed h) (I.viaRule (guarded trees (regional cuts base)))

theorem byRegion_spec (h : I.feasible all) {base : RegionRule} {trees : CutTrees}
    {cuts : MinCutSolver} (mc : MinimumCut cuts) (gh : GomoryHu trees)
    (hr : RegionGoal base) :
    let alg := I.viaRule (guarded trees (regional cuts base))
    I.feasible (I.byRegion h trees cuts base).edges ∧ I.acyclic (I.byRegion h trees cuts base).edges ∧
    (∀ F, I.feasible F → (I.byRegion h trees cuts base).value ≤ (2-halfPow (10^39))*I.cost F) ∧
    (I.routine gain (I.seed h) alg).calls gain ≤ 21307*I.N*I.N*I.N*I.N :=
  I.reduce_to_region _ mc gh (I.seed_bound h) hr

end ConstrainedForest.Instance
#print axioms ConstrainedForest.Instance.seed_bound
