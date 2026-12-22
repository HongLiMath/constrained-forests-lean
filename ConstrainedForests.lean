import ForestSubroutines
/-! End-to-end result for the deterministic algorithm, including infeasibility detection, acyclicity, cost and the outer call bound. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet Off FG Kruskal Planar TrailSystem

namespace Subroutines
variable (R : Subroutines) (I : Instance)

def round : I.Rounder :=
  I.viaRule (guarded R.trees (regional R.cuts (tryRegion (allStrips R.strip))))

def forest (h : I.feasible all) : I.Forest := I.solve (I.seed h) (R.round I)

def run : Option I.Forest :=
  if h : I.test all=true then some (R.forest I ((I.test_spec _).mp h)) else none

theorem no_solution : R.run I=none ↔ ¬∃ F, I.feasible F := by
  rw [I.feasible_iff_full,←I.test_spec,run]
  split
  · rename_i h
    exact ⟨(fun a => nomatch a),fun a => (a h).elim⟩
  · rename_i h
    exact ⟨fun _ => h,fun _ => rfl⟩

variable {R} (hr : R.External)
include hr
theorem External.rounds : I.Rounds gain (R.round I) :=
  I.obtain_rounder (guard_correct hr.cutTree
    (region_correct hr.minCut (trials_correct (strips_correct hr.strips))))

theorem External.bound (h : I.feasible all) :
    let F := R.forest I h
    I.feasible F.edges ∧ I.acyclic F.edges ∧
    (∀ G, I.feasible G → F.value ≤ (2-halfPow (10^39))*I.cost G) ∧
    (I.routine gain (I.seed h) (R.round I)).calls gain ≤ 21307*I.N*I.N*I.N*I.N :=
  I.byTrials_spec h hr.minCut hr.cutTree (strips_correct hr.strips)

theorem External.approximation (h : ∃ G, I.feasible G) :
    ∃ F : I.Forest, R.run I=some F ∧ I.feasible F.edges ∧ I.acyclic F.edges ∧
      ∀ G, I.feasible G → I.cost F.edges ≤ (2-halfPow (10^39))*I.cost G := by
  have hf : I.feasible all := I.feasible_iff_full.mp h
  obtain ⟨ha,hb,hc,_⟩ := hr.bound I hf
  exact ⟨R.forest I hf,by rw [run,dif_pos ((I.test_spec all).mpr hf)],ha,hb,hc⟩

#print axioms External.approximation
#print axioms External.bound
#print axioms no_solution
end Subroutines
end ConstrainedForest.Instance
