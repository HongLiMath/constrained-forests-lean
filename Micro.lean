import Pitch
/-! The microprice rounding: monotonicity and pointwise inflation. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding
def microExp := gamExp-1
def tax := (1-2*gammaCF)⁻¹
def micro (v p : Rat) := raw microExp v p * tax
def breakpoint (p : Rat) := pivot (p/pitch microExp p)

theorem step_eq : halfPow microExp = 2*gammaCF := by
  have he : microExp + 1 = gamExp := by decide +kernel
  have h : 2*halfPow 1 = 1 := by decide +kernel
  unfold gammaCF
  rw [← he,hp_add, Rat.mul_comm (halfPow microExp),← Rat.mul_assoc,h,Rat.one_mul]

theorem tax_specs {g : Rat} (hs : 11000*g ≤ 1) :
    0 < (1-2*g)⁻¹ ∧ (1-2*g)⁻¹ ≤ 2 ∧ (1-2*g)*(1-2*g)⁻¹ = 1 := by
  have h1 : 0 < 1-2*g := by grind
  have he := Rat.mul_inv_cancel _ (Rat.ne_of_gt h1)
  refine ⟨Rat.inv_pos.mpr h1,?_,he⟩
  apply Rat.le_of_mul_le_mul_left _ h1
  rw [he]; grind

theorem tax_pos : 0 < tax := (tax_specs gamma_small).1
theorem tax_le : tax ≤ 2 := (tax_specs gamma_small).2.1
theorem tax_eq : (1-2*gammaCF)*tax = 1 := (tax_specs gamma_small).2.2

theorem micro_zero {v : Rat} (hv : 0 ≤ v) (h1 : v < 1) : micro v 0 = 0 := by
  have hf : ((0:Rat)/pitch microExp 0 + v).floor = 0 := by
    rw [Rat.div_def,Rat.zero_mul,Rat.zero_add]
    exact floor_eq (by rw [Rat.intCast_zero]; exact hv) (by rw [Rat.intCast_zero,Rat.zero_add]; exact h1)
  unfold micro raw digit
  rw [hf,Rat.intCast_zero,Rat.zero_mul,Rat.zero_mul]

theorem micro_pos_calc {p g a r : Rat} (hp : 0 < p) (hg : 0 < g) (hs : 11000*g ≤ 1)
    (ht : (1-2*g)*a = 1) (hr : p-2*g*p ≤ r) (hr' : r ≤ p+2*g*p) :
    p ≤ r*a ∧ r*a ≤ (1+5*g)*p := by
  have h0 : 0 < 1-2*g := by grind
  have hx := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt (Rat.mul_pos hg hp))
  have hm : (1-2*g)*(r*a) = r := by
    rw [Rat.mul_comm r,← Rat.mul_assoc,ht,Rat.one_mul]
  constructor <;> apply Rat.le_of_mul_le_mul_left _ h0 <;> rw [hm] <;> grind

theorem micro_pos {p v : Rat} (hp : 0 < p) (hv : 0 ≤ v) (h1 : v ≤ 1) :
    p ≤ micro v p ∧ micro v p ≤ (1+5*gammaCF)*p := by
  have ht : pitch microExp p ≤ 2*gammaCF*p := by
    rw [pitch,step_eq,Rat.mul_comm (baseTwo p)]
    exact Rat.mul_le_mul_of_nonneg_left (decade_bounds hp).1 (Rat.le_of_lt (Rat.mul_pos
      (by decide +kernel) gamma_pos))
  have he := raw_error microExp p hv h1
  have hcalc : ∀ x h k u : Rat, h ≤ k → x-h ≤ u → u ≤ x+h → x-k ≤ u ∧ u ≤ x+k :=
    by intros; grind
  obtain ⟨hl,hu⟩ := hcalc _ _ _ _ ht he.1 he.2.1
  exact micro_pos_calc hp gamma_pos gamma_small tax_eq hl hu

theorem micro_bounds {p v : Rat} (hp : 0 ≤ p) (hv : 0 ≤ v) (h1 : v < 1) :
    p ≤ micro v p ∧ micro v p ≤ (1+5*gammaCF)*p := by
  by_cases hz : p = 0
  · rw [hz,micro_zero hv h1,Rat.mul_zero]
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  · exact micro_pos (Rat.not_le.mp (fun he => hz (Rat.le_antisymm he hp))) hv (Rat.le_of_lt h1)

theorem micro_mono {v : Rat} (hv : 0 ≤ v) (h1 : v < 1) : Kruskal.MonoOn (micro v) := by
  intro p q hp hle
  by_cases hz : p = 0
  · rw [hz,micro_zero hv h1]
    have hq := Rat.le_trans hp hle
    exact Rat.le_trans hq (micro_bounds hq hv h1).1
  · have ht := Rat.not_le.mp (fun he => hz (Rat.le_antisymm he hp))
    exact Rat.mul_le_mul_of_nonneg_right
      (raw_mono ht hle hv (Rat.le_of_lt h1) (fun _ => rfl)) (Rat.le_of_lt tax_pos)
end ConstrainedForest.Rounding
