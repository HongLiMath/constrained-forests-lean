import TripleExtension
/-! The initial forest and the grid obey their bounds against fractional comparators. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet

variable {I : Instance} {x : I.Point}

theorem ratio_range : 1 ≤ 2-halfPow (10^39) ∧ 2-halfPow (10^39) < 2 := by
  obtain ⟨hg,hs,he,hu⟩ := gain_bounds
  have hl := Rat.le_trans hu (square_small hg hs).2.2.2
  exact (show ∀ a : Rat, 0 < a → a ≤ 1 → 1 ≤ 2-a ∧ 2-a < 2 by intros; grind) _ he hl

theorem Relaxation.nonnegative (h : I.Relaxation x) : 0 ≤ I.weight x :=
  rs_nonneg (xs:=List.finRange I.m) (f:=fun e => I.price e*x e)
    (fun e _ => Rat.mul_nonneg (I.nonneg e) (h.box e).1)

theorem Relaxation.full (h : I.Relaxation x) : I.feasible all := by
  intro S hs
  have hu := h.cut S hs
  rw [I.capY_sum] at hu
  obtain ⟨e,_,he⟩ := rs_pos (lt_le (show (0:Rat)<1 by decide) hu)
  refine ⟨e,rfl,?_⟩
  intro hh
  change S (I.left e)=S (I.right e) at hh
  simp [Instance.cutBit,hh] at he

theorem Relaxation.grid (h : I.Relaxation x) :
    I.weight (I.gridPoint x) ≤ 2*(1+2*fourth (I.N:Rat)⁻¹)*I.weight x := by
  have hn : (2:Rat) ≤ (I.N:Rat) :=
    Rat.natCast_le_natCast.mpr (show 2 ≤ I.N by unfold N; omega)
  have hm : (I.m:Rat) ≤ (I.N:Rat) := Rat.natCast_le_natCast.mpr (by unfold N; omega)
  let s := 2*(1+2*fourth (I.N:Rat)⁻¹)
  change rs (List.finRange I.m) (fun e => I.price e*I.gridPoint x e) ≤
    s*rs (List.finRange I.m) (fun e => I.price e*x e)
  rw [←rs_smul]
  apply rs_mono_fin
  intro e
  have hp : I.gridPoint x e ≤ s*x e := grid_price hn Rat.natCast_nonneg hm (h.box e).1
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hp (I.nonneg e)) (by grind)

variable (I)
theorem seed_fractional {x : I.Point} (h : I.feasible all) (hd : I.Relaxation x) :
    (I.seed h).value=0 ∨ (0 < (I.terminals:Rat) ∧
    (I.terminals:Rat)*(I.seed h).value ≤ (2*(I.terminals:Rat)-2)*I.weight x) := by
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
    have hu : I.growth qs ≤ pairCost x I.price :=
      g.dual (fun e => (hd.box e).1) (fun _ _ => rfl) hd.cut
    rw [I.pair_weight] at hu
    have hc := Rat.mul_le_mul_of_nonneg_left hp (show 0 ≤ (I.terminals:Rat) by grind)
    have ht' : I.growth qs ≤ (I.terminals:Rat)*I.time qs := g.growth_bounds.2
    have hh := Rat.mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 2*(I.terminals:Rat)-2 by grind)
    apply Rat.le_trans _ hh
    grind
end ConstrainedForest.Instance
