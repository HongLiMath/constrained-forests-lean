import GroupScale
/-! Tied fine levels have the same group parameters. Their original
bottleneck prices vary by at most the prescribed factor. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal Rounding
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
theorem micro_nonneg {p : Rat} (hp : 0 ≤ p) : 0 ≤ H.microPrice d p :=
  Rat.le_trans hp (H.micro_up d hp).1
theorem micro_positive {p : Rat} (hp : 0 < p) : 0 < H.microPrice d p :=
  lt_le hp (H.micro_up d (Rat.le_of_lt hp)).1
theorem fine_order' : MonoOn (H.fineLabel d) :=
  fun _ _ hp he => fine_order _ _ _ (H.micro_nonneg d hp) (H.micro_order d _ _ hp he)
theorem coarse_order' : MonoOn (H.rounded d) :=
  fun _ _ hp he => coarse_order _ _ _ (H.micro_nonneg d hp) (H.micro_order d _ _ hp he)
theorem fine_agree {p r : Rat} (hp : 0 < p) (hr : 0 < r)
    (he : H.fineLabel d p = H.fineLabel d r) :
    H.inBuffer d p = H.inBuffer d r ∧ H.alpha d p = H.alpha d r ∧ H.theta d p = H.theta d r ∧
    H.rounded d p = H.rounded d r ∧ (H.inBuffer d p = true → H.microPrice d p = H.microPrice d r) := by
  obtain ⟨h1,h2,h3⟩ := fine_refines _ (H.micro_positive d hp) (H.micro_positive d hr) he
  refine ⟨?_,?_,?_,h2,h3⟩ <;> simp only [alpha,theta,inBuffer,exponent,h1]

theorem fine_ratio {p r : Rat} (hp : 0 < p) (hr : 0 < r)
    (he : H.fineLabel d p = H.fineLabel d r) : r ≤ (1+5*H.alpha d p)*p := by
  obtain ⟨_,_,_,hg,hm⟩ := H.fine_agree d hp hr he
  unfold alpha
  split
  next h =>
    apply Rat.le_trans (H.micro_up d (Rat.le_of_lt hr)).1
    rw [← hm h]
    exact (H.micro_up d (Rat.le_of_lt hp)).2
  · have ht := (H.rounded_bound d hr).1
    rw [← hg] at ht
    exact Rat.le_trans ht (Rat.le_trans (H.rounded_bound d hp).2
      ((show ∀ a b : Rat, 0 < a → 0 < b → (1+2*a)*b ≤ (1+5*a)*b by
        intro a b ha hb
        exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hb)) _ _ (hp_pos _) hp))

theorem fine_weaker {p r : Rat} (hp : 0 < p) (hr : 0 ≤ r)
    (h : H.fineLabel d p ≤ H.fineLabel d r) : p ≤ (1+5*H.alpha d p)*r := by
  have hr' : 0 < r := by
    apply Rat.not_le.mp
    intro hx
    rw [Rat.le_antisymm hx hr,H.fine_zero'] at h
    exact Rat.not_le.mpr (H.fine_pos d hp) h
  by_cases he : H.fineLabel d p = H.fineLabel d r
  · rw [(H.fine_agree d hp hr' he).2.1]
    exact H.fine_ratio d hr' hp he.symm
  · have hpr := Rat.not_le.mp (fun hx => he (Rat.le_antisymm h (H.fine_order' d _ _ hr hx)))
    exact Rat.le_trans (Rat.le_of_lt hpr)
      ((show ∀ a x : Rat, 0 < a → 0 ≤ x → x ≤ (1+5*a)*x by
        intro a x ha hx
        have := Rat.mul_nonneg (Rat.le_of_lt ha) hx
        grind) _ _ (lt_le gamma_pos (H.alpha_range d p).1) hr)

theorem rounded_strict {p r : Rat} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (h : H.rounded d p < H.rounded d r) : H.fineLabel d p < H.fineLabel d r := by
  have hlt := Rat.not_le.mp (fun hh => Rat.not_lt.mpr (H.coarse_order' d _ _ hr hh) h)
  have hw := H.fine_order' d _ _ hp (Rat.le_of_lt hlt)
  apply Rat.not_le.mp
  intro hg
  have hpr := le_lt hp hlt
  have hf := Rat.le_antisymm hw hg
  by_cases hz : p = 0
  · rw [hz,H.fine_zero'] at hf
    exact Rat.not_lt.mpr (by rw [← hf]; exact Rat.le_refl) (H.fine_pos d hpr)
  · have he := H.fine_agree d (Rat.not_le.mp (fun hl => hz (Rat.le_antisymm hl hp))) hpr hf
    exact Rat.not_lt.mpr (by rw [he.2.2.2.1]; exact Rat.le_refl) h

theorem regular_fine {p r : Rat} (hp : 0 < p) (hr : 0 < r)
    (hb : H.inBuffer d p = false) (hc : H.rounded d p = H.rounded d r) :
    H.fineLabel d p = H.fineLabel d r := by
  let q := H.phase d
  have hp' := H.micro_positive d hp
  have hr' := H.micro_positive d hr
  have hj : decade (H.microPrice d p) = decade (H.microPrice d r) := by
    have hc' : coarse q (H.microPrice d p) = coarse q (H.microPrice d r) := hc
    have h1 : ¬decade (H.microPrice d p) < decade (H.microPrice d r) :=
      fun h => Rat.not_lt.mpr (by rw [hc']; exact Rat.le_refl) (Rounding.across q hp' hr' h).2
    have h2 : ¬decade (H.microPrice d r) < decade (H.microPrice d p) :=
      fun h => Rat.not_lt.mpr (by rw [hc']; exact Rat.le_refl) (Rounding.across q hr' hp' h).2
    omega
  unfold inBuffer at hb
  simp only [fineLabel,fine,hp',hr',if_true,← hj,hb,Bool.false_eq_true,if_false]
  simp only [rounded,coarse,hp',hr',if_true,← hj,raw_adjacent,pitch,baseTwo] at hc
  exact (show ∀ a b x : Rat, a+x=b+x → a=b by intros; grind) _ _ _ hc
end ConstrainedForest.Instance.TrailSystem
