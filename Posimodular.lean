import Loss
/-! Disjoint trace regions and posimodularity of an undirected cut.
The height argument will use two applications of the last inequality. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

theorem bit_posimod (a b c d : Bool) :
    ind ((a && !c) != (b && !d)) + ind ((c && !a) != (d && !b)) ≤
      ind (a != b) + ind (c != d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem ind_disj3 {α : Type} {A B C : BSet α} (ha : disj A B) (hb : disj A C)
    (hc : disj B C) (v : α) : ind (A v)+ind (B v)+ind (C v) ≤ 1 := by
  cases he : A v with
  | true => rw [ha _ he,hb _ he]; decide +kernel
  | false =>
    cases he' : B v with
    | true => rw [hc _ he']; decide +kernel
    | false => cases C v <;> decide +kernel

namespace Instance
variable (I : Instance)
theorem capY_posimod {y : I.Point} (hy : ∀ e, 0 ≤ y e) (A B : I.Cut) :
    I.capY y (diff A B) + I.capY y (diff B A) ≤ I.capY y A + I.capY y B := by
  simp only [I.capY_sum,← rs_add]
  apply rs_mono_fin
  intro e
  rw [← Rat.mul_add,← Rat.mul_add]
  exact Rat.mul_le_mul_of_nonneg_left (bit_posimod _ _ _ _) (hy e)

theorem a_disj3 {y : I.Point} (hy : ∀ e, 0 ≤ y e) (U : I.Cut) {A B C : I.Cut}
    (ha : disj A B) (hb : disj A C) (hc : disj B C) :
    I.aCut U y A + I.aCut U y B + I.aCut U y C ≤ I.boundaryMass U y := by
  unfold aCut boundaryMass boundary
  rw [← rs_add,← rs_add]
  apply rs_mono_fin
  intro e
  rw [← Rat.add_mul,← Rat.add_mul]
  apply Rat.mul_le_mul_of_nonneg_right _ (hy e)
  unfold chargeOn
  split
  · exact ind_disj3 ha hb hc _
  · simp; exact Rat.le_refl

theorem p_posimod {y : I.Point} (hy : ∀ e, 0 ≤ y e) (U A B : I.Cut) :
    I.pCut U y (diff A B) + I.pCut U y (diff B A) ≤ I.pCut U y A + I.pCut U y B := by
  simp only [I.p_within]
  exact I.capY_posimod (I.within_nonneg hy _) _ _

def middle (A B H : I.Cut) := diff (diff H A) B
theorem middle_cut {y : I.Point} (hy : ∀ e, 0 ≤ y e) (U : I.Cut) {A B : I.Cut}
    (hd : disj A B) (H : I.Cut) :
    I.pCut U y (diff A H)+I.pCut U y (diff B H)+I.pCut U y (I.middle A B H)
      ≤ I.pCut U y A+I.pCut U y B+I.pCut U y H := by
  have e : diff B (diff H A) = diff B H := by
    funext v
    cases hb : B v with
    | false => simp [diff,hb]
    | true => simp [diff,hb,disj_symm hd _ hb]
  have h1 := I.p_posimod hy U A H
  have h2 := I.p_posimod hy U B (diff H A)
  rw [e] at h2
  unfold middle
  grind

theorem middle_ports {y : I.Point} (hy : ∀ e, 0 ≤ y e) (U : I.Cut) {A B : I.Cut}
    (hd : disj A B) (H : I.Cut) :
    I.aCut U y A + I.aCut U y B + I.aCut U y (I.middle A B H) ≤ I.boundaryMass U y ∧
    I.aCut U y (diff A H) + I.aCut U y (diff B H) + I.aCut U y H ≤ I.boundaryMass U y := by
  constructor
  · apply I.a_disj3 hy U hd
    · intro v hv; simp [middle,diff,hv]
    · intro v hv; simp [middle,diff,hv]
  · apply I.a_disj3 hy U
    · intro v hv
      simp [diff] at hv
      simp [diff,hd _ hv.1]
    · intro v hv; simp [diff] at hv; exact hv.2
    · intro v hv; simp [diff] at hv; exact hv.2

end Instance
end ConstrainedForest
