import Width
/-! Restricting a minimal forest to a union of its components preserves
both feasibility and the private required cut of each retained edge. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
namespace BSet
variable {α : Type}
theorem cap_left (A B : BSet α) : sub (cap A B) A := fun _ h => ((Bool.and_eq_true _ _).mp h).1
theorem cap_right (A B : BSet α) : sub (cap A B) B := fun _ h => ((Bool.and_eq_true _ _).mp h).2
theorem cap_mono {A B : BSet α} (h : sub A B) (M : BSet α) :
    sub (cap A M) (cap B M) := by
  intro v hv
  obtain ⟨ha,hm⟩ := (Bool.and_eq_true _ _).mp hv
  exact (Bool.and_eq_true _ _).mpr ⟨h v ha,hm⟩
end BSet
namespace Instance
variable (I : Instance)

def withinF (F : I.Edges) (S : I.Cut) := cap F (I.inner S)

theorem restrict_terminal {S : I.Cut} (hz : I.f S = false) :
    Proper.terminal (I.restricted S hz).f = I.terminalsIn S := by
  apply BSet.ext
  intro v
  change I.f (cap S (Proper.singleton v)) = true ↔ I.terminalsIn S v = true
  rw [I.trace_in]
  cases he : S v with
  | true =>
    rw [cap_eq_of_sub (point_sub he)]
    exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | false =>
    have hv : cap S (Proper.singleton v) = nil := by
      apply BSet.ext
      intro u
      simp only [cap,Bool.and_eq_true,nil,Proper.singleton,beq_iff_eq]
      grind
    simp [hv,I.proper.empty]

theorem miss_inside {F : I.Edges} {S X : I.Cut} (hs : I.misses F S)
    (hx : I.misses (I.withinF F S) X) : I.misses F (cap S X) := by
  intro e he
  have hh := hs e he
  cases hv : S (I.left e) with
  | false => simp [cap,← hh,hv]
  | true =>
    have hm : I.withinF F S e = true := by simp [withinF,cap,he,inner,← hh,hv]
    simp [cap,← hh,hv,hx e hm]

theorem within_feasible {F : I.Edges} {S : I.Cut} (hs : I.misses F S)
    (hf : I.feasible F) (hz : I.f S = false) :
    (I.restricted S hz).feasible (I.withinF F S) :=
  I.restricted_feasible.mpr (fun _ hx => (I.feasible_cuts _).mp hf _ (I.miss_inside hs hx))

theorem within_minimal {F : I.Edges} {S : I.Cut} (hs : I.misses F S)
    (hf : I.minimal F) (hz : I.f S = false) :
    (I.restricted S hz).minimal (I.withinF F S) := by
  refine ⟨I.within_feasible hs hf.1 hz,?_⟩
  intro e he
  have ⟨he',hl,hr⟩ : F e = true ∧ S (I.left e) = true ∧ S (I.right e) = true :=
    by simpa only [withinF,cap,inner,Bool.and_eq_true] using he
  obtain ⟨X,hx,hc,hu⟩ := hf.2 e he'
  have hm : I.misses F (diff X S) := by
    intro d hd
    unfold diff
    rw [hs d hd]
    by_cases hh : I.crosses d X
    · have := hu d hd hh
      subst d
      simp [hr]
    · rw [show X (I.left d) = X (I.right d) from Classical.byContradiction hh]
  have ho := (I.feasible_cuts _).mp hf.1 _ hm
  have ha : I.f (cap S X) = true := by
    have hsub : sub (diff X S) X := cap_left _ _
    have heq : diff X (diff X S) = cap S X := by
      funext v; cases a : S v <;> cases b : X v <;> simp [diff,cap,a,b]
    rw [← heq,I.proper.remove ho hsub,hx]
  exact ⟨X,ha,hc,fun d hd => hu d (cap_left _ _ d hd)⟩

theorem inside_active {F : I.Edges} {S : I.Cut} (hs : sub F (I.inner S)) (A : I.Cut) :
    I.activeDegree F A = I.activeDegree F (cap S A) := by
  apply rs_congr
  intro v _
  cases hv : S v with
  | true => simp [cap,hv]
  | false =>
    have hd : I.deg F v = 0 := by
      apply rs_eq_zero
      intro e _
      cases he : F e with
      | false => simp
      | true =>
        have ⟨hl,hr⟩ := (Bool.and_eq_true _ _).mp (hs e he)
        have h0 : (I.left e == v) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rw [eq_of_beq h,hv] at hl; contradiction
        have h1 : (I.right e == v) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rw [eq_of_beq h,hv] at hr; contradiction
        simp [cutBit,Proper.singleton,h0,h1]
    rw [hd,Rat.mul_zero,Rat.mul_zero]

theorem degree_region {F : I.Edges} {S : I.Cut} (hs : I.misses F S) (hf : I.minimal F) :
    I.activeDegree (I.withinF F S) (Proper.terminal I.f) ≤ 2*mass (I.terminalsIn S) := by
  have hz := (I.feasible_cuts _).mp hf.1 S hs
  let J := I.restricted S hz
  have hm := I.within_minimal hs hf hz
  have ha : ∀ v, J.f (Proper.singleton v) = true ↔ I.terminalsIn S v = true := by
    intro v
    rw [← I.restrict_terminal hz]
    exact Iff.rfl
  have hd := J.degree_many hm _ ha (I.components F).rep
    (fun e he => (I.components F).rep_eq.mpr (I.edge_connected (cap_left _ _ e he)))
    nil (by intro v hv; contradiction)
  rw [mass_nil,Rat.mul_zero,Rat.sub_eq_add_neg,show -(0:Rat)=0 by decide +kernel,Rat.add_zero] at hd
  rw [I.inside_active (F:=I.withinF F S) (S:=S) (cap_right _ _)]
  exact hd

end Instance
end ConstrainedForest
