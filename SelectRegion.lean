import MinRegion
/-! Selecting a connected zero region. These are the only uses of
the external pinned minimum-cut theorem in the local search. -/
set_option autoImplicit false
namespace ConstrainedForest

def lamExp : Nat := 10000*L₂
def lambdaCF : Rat := halfPow lamExp
def thresholdCF : Rat := 2-lambdaCF

theorem hp_mul (a k : Nat) : halfPow (a*k) = halfPow a ^ k := by
  induction k with
  | zero => rw [Nat.mul_zero,Rat.pow_zero]; exact Rat.pow_zero _
  | succ k ih => rw [Nat.mul_succ,hp_add,ih,Rat.pow_succ]

theorem lambda_scale : gain = lambdaCF ^ 6 := by
  unfold lambdaCF gain
  rw [← hp_mul,show lamExp*6 = gExp by decide +kernel]

theorem lambda_pos : 0 < lambdaCF := hp_pos _
theorem lambda_small : 11000*lambdaCF ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 14 ≤ lamExp by decide +kernel)) (by decide +kernel : (0:Rat) ≤ 11000))
      (by decide +kernel : 11000*halfPow 14 ≤ 1)
theorem threshold_arithmetic {q : Rat} (h : 0 < q) (hk : 11000*q ≤ 1) :
    0 < 2-q ∧ 2-q ≤ 2 := by grind
theorem threshold_bounds : 0 < thresholdCF ∧ thresholdCF ≤ 2 :=
  threshold_arithmetic lambda_pos lambda_small

namespace Instance
open BSet
variable (I : Instance)

theorem keep_connected (U : I.Cut) (y : I.Point) (a : I.Vertex) :
    I.keepAt (I.keepAt U y a) y a = I.keepAt U y a := by
  let W := I.keepAt U y a
  let S := I.keepAt W y a
  have ha : W a = true := (I.components _).refl _
  have hs : S a = true := (I.components _).refl _
  have hw : I.misses (I.internalEdges U y) W :=
    (I.components_spec _ _).mp ((I.components _).stable_cell a)
  have hsub : sub S W := I.keep_subset ha y
  have hm : I.misses (I.internalEdges U y) S := by
    intro e he
    have hw' := hw e he
    cases hl : W (I.left e) with
    | true =>
      have hr : W (I.right e) = true := hw'.symm.trans hl
      have hsp : I.support y e = true := (Bool.and_eq_true _ _ |>.mp he).2
      have he' : I.internalEdges W y e = true := by simp [internalEdges,cap,inner,hl,hr,hsp]
      exact (I.components_spec _ _).mp ((I.components _).stable_cell a) e he'
    | false =>
      have h1 := hsub (I.left e)
      have h2 := hsub (I.right e)
      cases hu : S (I.left e) <;> cases hv : S (I.right e) <;> grind
  have h2 : sub W S := (I.components _).sub_of_stable ((I.components_spec _ _).mpr hm) hs
  change S = W
  exact BSet.ext (fun v => ⟨hsub v,h2 v⟩)

structure Region where
  U : I.Cut
  a : I.Vertex

def chooseRegion (y : I.Point) (t : Rat) (cut : I.PinCut) : Option I.Region :=
  let U := I.initialRegion y t cut
  ((List.finRange I.n).find? (I.terminalsIn U)).map (fun a => ⟨I.keepAt U y a,a⟩)

structure Chosen (y : I.Point) (t : Rat) (R : I.Region) : Prop where
  minimum : I.MinimumRegion y t R.U
  hub : I.terminalsIn R.U R.a = true
  zero : I.f R.U = false
  second : ∃ b, R.a ≠ b ∧ I.terminalsIn R.U b = true
  connected : I.keepAt R.U y R.a = R.U

theorem choose_spec {y : I.Point} {t : Rat} {cut : I.PinCut}
    (hc : I.Covers y) (hy : ∀ e, 0 ≤ y e) (ht : 0 < t) (ht' : t ≤ 2)
    (hm : I.MinPins y cut) (hn : ¬I.feasible nil) :
    ∃ R, I.chooseRegion y t cut = some R ∧ I.Chosen y t R := by
  let U := I.initialRegion y t cut
  have hu : I.MinimumRegion y t U := I.initialRegion_spec ht hm hn
  change ∃ R, ((List.finRange I.n).find? (I.terminalsIn U)).map
    (fun a => (⟨I.keepAt U y a,a⟩ : I.Region)) = some R ∧ I.Chosen y t R
  cases he : (List.finRange I.n).find? (I.terminalsIn U) with
  | none =>
    obtain ⟨v,hv⟩ := hu.live
    exact False.elim ((List.find?_eq_none.mp he v (mem_all v)) hv)
  | some a =>
    have ha := List.find?_some he
    obtain ⟨hmin,htr⟩ := I.keep_exact hy hu ha
    have hmem : I.terminalsIn (I.keepAt U y a) a = true := by rw [htr]; exact ha
    have hz := I.zero_small hc ht' hmin.toSmallTrace
    exact ⟨⟨I.keepAt U y a,a⟩,rfl,hmin,hmem,hz,I.live_pair hz hmem,I.keep_connected U y a⟩

abbrev MinCutSolver := (J : Instance) → J.Point → J.PinCut

def MinimumCut (cuts : MinCutSolver) : Prop :=
  ∀ (J : Instance) (y : J.Point), (∀ e, 0 ≤ y e) → J.MinPins y (cuts J y)

abbrev RegionRule := (J : Instance) → J.Point → J.Region → J.Action

def regional (cuts : MinCutSolver) (base : RegionRule) : Rule :=
  fun J y =>
    match J.chooseRegion y thresholdCF (cuts J y) with
    | none => .separate (J.cutRow all)
    | some R => base J y R

def RegionGoal (base : RegionRule) : Prop :=
  ∀ (J : Instance) (y : J.Point) (R : J.Region), J.normal y → 1 ≤ (J.N:Rat)*(gain*gain) →
    J.Covers y → J.Chosen y thresholdCF R → J.Justified gain y (base J y R)

theorem region_correct {base : RegionRule} {cuts : MinCutSolver} (mc : MinimumCut cuts)
    (hr : RegionGoal base) : CoveredGoal gain (regional cuts base) := by
  intro J y hy hg hn hc
  have hyp := J.normal_nonneg hy
  obtain ⟨R,he,ch⟩ := J.choose_spec hc hyp threshold_bounds.1 threshold_bounds.2 (mc J y hyp) hn
  unfold regional
  rw [he]
  exact hr J y R hy hg hc ch

theorem reduce_to_region (seed : I.Forest) {base : RegionRule} {trees : CutTrees}
    {cuts : MinCutSolver} (mc : MinimumCut cuts) (gh : GomoryHu trees)
    (gw : I.seedGW seed) (hr : RegionGoal base) :
    let alg := I.viaRule (guarded trees (regional cuts base))
    I.feasible (I.solve seed alg).edges ∧ I.acyclic (I.solve seed alg).edges ∧
    (∀ F, I.feasible F → (I.solve seed alg).value ≤ (2-halfPow (10^39))*I.cost F) ∧
    (I.routine gain seed alg).calls gain ≤ 21307*I.N*I.N*I.N*I.N :=
  I.reduce_to_local seed _ gw (guard_correct gh (region_correct mc hr))

end Instance
end ConstrainedForest
#print axioms ConstrainedForest.Instance.reduce_to_region
