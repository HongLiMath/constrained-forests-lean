import PhaseSearch
/-! Phase schedule and right-endpoint price rounding.
The phase space is represented by one bounded integer. -/
set_option autoImplicit false
namespace ConstrainedForest
def K₂ : Nat := 2^64
def T₂ : Nat := 10*K₂
def n₂ : Nat := L₂*T₂+4*L₂
def μ := halfPow 64
def χ := halfPow (10*L₂)
def lambdaC := halfPow (L₂/2)
def R₀ : Nat := 20000*(220000+1440)
def B₀ : Nat := 1000*R₀

theorem level_const : L₂ = 100*B₀*K₂ := by decide +kernel
theorem K_pos : 0 < K₂ := by decide +kernel
theorem T_pos : 0 < T₂ := by decide +kernel
theorem L_pos : 0 < L₂ := by decide +kernel
theorem mu_spec : 0 < μ ∧ (K₂:Rat)*μ = 1 := ⟨hp_pos _,hp_recip _⟩

namespace Rounding
abbrev Phase := Fin n₂
def origin : Phase := ⟨0,by decide +kernel⟩
def offset (q : Phase) (j : Int) := (rotate (-j) q).val
def buffer (q : Phase) (j : Int) := bufferedAt (L₂*T₂) q j
def resolution (q : Phase) (j : Int) :=
  if offset q j < L₂*T₂ then 2*L₂ - offset q j / T₂ else L₂/2

theorem buffer_iff (q : Phase) (j : Int) : buffer q j = true ↔ L₂*T₂ ≤ offset q j :=
  decide_eq_true_iff
theorem regular_iff (q : Phase) (j : Int) : buffer q j = false ↔ offset q j < L₂*T₂ := by
  simp [buffer,bufferedAt,offset,Nat.not_le]

theorem regular_case {q : Phase} {j : Int} (h : buffer q j = false) :
    resolution q j = 2*L₂ - offset q j / T₂ ∧
    L₂ < resolution q j ∧ resolution q j ≤ 2*L₂ := by
  have hh := (regular_iff q j).mp h
  have ht := (Nat.div_lt_iff_lt_mul T_pos).mpr hh
  rw [resolution,if_pos hh]
  exact ⟨rfl,by omega,Nat.sub_le _ _⟩
theorem buffer_case {q : Phase} {j : Int} (h : buffer q j = true) :
    resolution q j = L₂/2 := by
  rw [resolution,if_neg (Nat.not_lt.mpr ((buffer_iff _ _).mp h))]

theorem resolution_bounds (q : Phase) (j : Int) :
    L₂/2 ≤ resolution q j ∧ resolution q j ≤ 2*L₂ := by
  cases he : buffer q j with
  | false =>
    have := (regular_case he).2
    omega
  | true => rw [buffer_case he]; omega

def coarse (q : Phase) (p : Rat) :=
  if 0 < p then raw (resolution q (decade p)) 1 p else 0
theorem coarse_zero (q : Phase) : coarse q 0 = 0 := by
  rw [coarse,if_neg (Rat.not_lt.mpr Rat.le_refl)]
theorem coarse_bound (q : Phase) {p : Rat} (h : 0 < p) :
    p ≤ coarse q p ∧ coarse q p ≤ (1 + halfPow (resolution q (decade p)))*p ∧
    coarse q p ≤ 2*baseTwo p := by
  rw [coarse,if_pos h]
  let k := resolution q (decade p)
  have hv : (0:Rat) ≤ 1 := by decide +kernel
  have he := raw_error k p hv Rat.le_refl
  refine ⟨he.2.2 rfl,Rat.le_trans he.2.1 ?_,(raw_band k h hv Rat.le_refl).2⟩
  rw [Rat.add_mul,Rat.one_mul,pitch,Rat.mul_comm (baseTwo p)]
  exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left (decade_bounds h).1
    (Rat.le_of_lt (hp_pos _)))

theorem coarse_order (q : Phase) : Kruskal.MonoOn (coarse q) := by
  intro x y hx hxy
  unfold coarse
  split
  next hp =>
    rw [if_pos (lt_le hp hxy)]
    exact raw_mono hp hxy (by decide +kernel) Rat.le_refl (fun h => by rw [h])
  split
  next hp =>
    exact Rat.le_trans (Rat.le_of_lt hp) ((raw_error _ _ (by decide +kernel : (0:Rat) ≤ 1) Rat.le_refl).2.2 rfl)
  exact Rat.le_refl
end Rounding
end ConstrainedForest
