import BufferBound
import Fine
/-! Parameters attached to each occupied fine level. -/
set_option autoImplicit false
namespace ConstrainedForest
open Rounding
theorem ten_gamma_le {k : Nat} (h : k ≤ 2*L₂) : 10*gammaCF ≤ halfPow k := by
  have hh : 4+k ≤ gamExp := by
    apply Nat.le_trans (Nat.add_le_add_left h 4)
    decide +kernel
  have ht : 10*halfPow 4 ≤ 1 := by decide +kernel
  have hu := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt (hp_pos k))
  rw [Rat.one_mul,Rat.mul_assoc,← hp_add] at hu
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (hp_anti hh) (by decide +kernel)) hu

theorem gamma_chi : 4096*gammaCF ≤ χ := by
  have ht : 4096*halfPow 12 ≤ 1 := by decide +kernel
  have hu := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt (hp_pos (10*L₂)))
  rw [Rat.one_mul,Rat.mul_assoc,← hp_add] at hu
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (hp_anti (show 12+10*L₂ ≤ gamExp by decide +kernel)) (by decide +kernel)) hu

theorem resolution_cost {k : Nat} (h : L₂/2 ≤ k ∧ k ≤ 2*L₂) :
    10*gammaCF ≤ halfPow k ∧ halfPow k ≤ lambdaC ∧ halfPow k ≤ 1 :=
  ⟨ten_gamma_le h.2,hp_anti h.1,Rat.le_trans (hp_anti (Nat.zero_le k)) (by decide +kernel)⟩

theorem gamma_le_hp {k : Nat} (h : k ≤ 2*L₂) : gammaCF ≤ halfPow k :=
  hp_anti (Nat.le_trans h (by decide +kernel : 2*L₂ ≤ gamExp))

theorem product_bound {a g p q r : Rat} (ha : 0 < a) (hs : a ≤ 1)
    (hg : 0 < g) (hk : 10*g ≤ a) (hp : 0 ≤ p)
    (hq : q ≤ (1+5*g)*p) (hr : r ≤ (1+a)*q) : r ≤ (1+2*a)*p := by
  have h1 := Rat.mul_le_mul_of_nonneg_left hq (show 0 ≤ 1+a by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_right hk hp
  have h3 := Rat.mul_le_mul_of_nonneg_right hs (Rat.mul_nonneg (Rat.le_of_lt hg) hp)
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Kruskal.Table I.n)
def exponent (p : Rat) := resolution (H.phase d) (decade (H.microPrice d p))
def alpha (p : Rat) := if H.inBuffer d p then gammaCF else halfPow (H.exponent d p)
def theta (p : Rat) := if H.inBuffer d p then χ else 4096*halfPow (H.exponent d p)
def fineLabel (p : Rat) := fine (H.phase d) (H.microPrice d p)

theorem exponent_range (p : Rat) : L₂/2 ≤ H.exponent d p ∧ H.exponent d p ≤ 2*L₂ :=
  resolution_bounds _ _
theorem alpha_range (p : Rat) : gammaCF ≤ H.alpha d p ∧ H.alpha d p ≤ halfPow L₂ := by
  unfold alpha inBuffer
  split
  · exact ⟨Rat.le_refl,gamma_le_hp (by decide +kernel)⟩
  next h =>
    have hh := regular_case (Bool.eq_false_iff.mpr h)
    exact ⟨gamma_le_hp hh.2.2,hp_anti (Nat.le_of_lt hh.2.1)⟩
theorem theta_range (p : Rat) :
    χ ≤ H.theta d p ∧ 4096*H.alpha d p ≤ H.theta d p ∧ H.theta d p ≤ 4096*halfPow L₂ := by
  have he := H.alpha_range d p
  unfold theta alpha
  split
  · have hh : χ ≤ halfPow L₂ := hp_anti (by decide +kernel : L₂ ≤ 10*L₂)
    exact ⟨Rat.le_refl,gamma_chi,Rat.le_trans hh
      ((show ∀ a : Rat, 0 < a → a ≤ 4096*a by intros; grind) _ (hp_pos _))⟩
  next h =>
    rw [alpha,if_neg h] at he
    have hh : χ ≤ halfPow (H.exponent d p) :=
      hp_anti (Nat.le_trans (H.exponent_range d p).2 (by decide +kernel : 2*L₂ ≤ 10*L₂))
    exact ⟨Rat.le_trans hh ((show ∀ a : Rat, 0 < a → a ≤ 4096*a by intros; grind) _ (hp_pos _)),
      Rat.le_refl,Rat.mul_le_mul_of_nonneg_left he.2 (by decide +kernel)⟩

theorem fine_pos {p : Rat} (hp : 0 < p) : 0 < H.fineLabel d p :=
  lt_le (twoZ_pos _) (fine_range _ (lt_le hp (H.micro_up d (Rat.le_of_lt hp)).1)).1
theorem fine_zero' : H.fineLabel d 0 = 0 := by rw [fineLabel,H.micro_zero',fine_zero]
theorem coarse_zero' : H.rounded d 0 = 0 := by rw [rounded,H.micro_zero',coarse_zero]

theorem rounded_bound {p : Rat} (hp : 0 < p) :
    p ≤ H.rounded d p ∧ H.rounded d p ≤ (1+2*halfPow (H.exponent d p))*p := by
  obtain ⟨h1,h2⟩ := H.micro_up d (Rat.le_of_lt hp)
  obtain ⟨h3,h4,_⟩ := coarse_bound (H.phase d) (lt_le hp h1)
  obtain ⟨h5,_,h6⟩ := resolution_cost (H.exponent_range d p)
  exact ⟨Rat.le_trans h1 h3,product_bound (hp_pos _) h6 gamma_pos h5 (Rat.le_of_lt hp) h2 h4⟩
end Instance.TrailSystem
end ConstrainedForest
