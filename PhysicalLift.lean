import CopyTally
/-! Physical lifting, with the vector bound in dual form. For the
original graph apply any metric row bounded by one, after normalization. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Off Kruskal
variable {I : Instance} {β : Type} {A : Palette I β} {H : I.TrailSystem} {d : Table I.n}
    {s : I.Site} {w : β → β → Rat} (o : β)
    (hs : s.Good) (hr : Reduction (I.copyGraph H.K s.y) H.G (marked H.P))
    (hc : H.Placed d s.y)
theorem forecast_le (A : Palette I β) (H : I.TrailSystem) (d : Table I.n) (hw : Charge w) :
    A.estimate H d o w ≤ A.prescribed H o w := by
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt I.copy_pos)
  apply rs_mono
  intro p _
  unfold forecast
  split
  · exact Rat.le_refl
  · have hn : 0 ≤ A.target o w p := hw.nn _ _
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ind_le _) hn)
      (by rw [Rat.one_mul]; exact Rat.le_refl)

variable [DecidableEq β]
include hs hr hc
theorem Fits.lift (h : A.Fits H d w) (hw : Charge w) :
    A.actual H d o w s.scaled ≤
      A.prescribed H o w + 10*A.error H d + (I.capY s.scaled H.K-H.r₀) := by
  have hu := Rat.le_trans (to_original o hs hr hc A hw)
    (h.comparison o hs hr hc hw.toTest)
  exact Rat.le_trans hu (Rat.add_le_add_right.mpr (price_add (forecast_le o A H d hw)
    (Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (5:Rat) ≤ 10) (A.error_nn H d))))

def Pure (A : Palette I β) (H : I.TrailSystem) (d : Table I.n) :=
  (∀ a, H.P a = true → A.outer (.site a) = A.terminal a) ∧
  (∀ j ∈ H.groups d, ∃ c, A.inner j = (fun _ => c)) ∧
  (∀ j ∈ H.retained d, ∀ k ∈ H.starts d, H.identified d k j → A.aligned j k) ∧
  (∀ j, A.force j = false) ∧ (∀ j k, A.miss j k = false)

omit hs hr hc [DecidableEq β] in
theorem Pure.fits (h : A.Pure H d) (hw : Test w) : A.Fits H d w :=
  ⟨h.1,fun _ hj _ hk hi => (h.2.2.1 _ hj _ hk hi).port,
     fun _ hj _ hk hi => (h.2.2.1 _ hj _ hk hi).ends hw⟩

omit hs hr hc in
theorem Pure.only_outer (h : A.Pure H d) : A.error H d = A.B₁ H d := by
  have h2 : A.B₂ H d = 0 := by
    apply rs_eq_zero
    intro j hj
    obtain ⟨c,he⟩ := h.2.1 j hj
    rw [he,changes_const,Rat.mul_zero]
  have h3 : A.B₃ H d = 0 := by
    apply rs_eq_zero
    intro j _; simp [h.2.2.2.1 j]
  have h4 : A.B₄ H d = 0 := by
    have hh : ∀ p ∈ H.G, A.damage H d p = 0 := by
      intro p _
      apply rs_eq_zero
      intro j _
      unfold damageAt; split <;> simp [h.2.2.2.2 j]
    rw [B₄,rs_eq_zero hh,Rat.mul_zero]
  simp [error,h2,h3,h4]

theorem Pure.vector (h : A.Pure H d) :
    ∀ w, Test w → A.measured H d o w ≤
      A.estimate H d o w + 10*A.B₁ H d + (I.capY s.scaled H.K-H.r₀) := by
  intro w hw
  have hh := (h.fits hw).comparison o hs hr hc hw
  rw [h.only_outer] at hh
  exact Rat.le_trans hh (Rat.add_le_add_right.mpr (Rat.add_le_add_left.mpr
    (Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (5:Rat) ≤ 10) (A.B₁_nn H d))))
end ConstrainedForest.Instance.TrailSystem.Palette
#print axioms ConstrainedForest.Instance.TrailSystem.Palette.Fits.lift
#print axioms ConstrainedForest.Instance.TrailSystem.Palette.Pure.vector
