import SafeRequests
/-! A fixed allotment of probability per label, with a residual law. No distinctness of labels is required. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {m : Law α} {v : Law β} {f g : α → Rat}

def remainder (Y : List β) (p : Rat) := 1-(Y.length:Rat)*p
def mix (Y : List β) (p : Rat) (a : β → Law α) (m : Law α) : Law α :=
  Y.flatMap (fun b => (a b).times p) ++ m.times (remainder Y p)

variable {Y : List β} {p : Rat} {a : β → Law α} {x : α} {b : β}

theorem mean_mix (Y : List β) (p : Rat) (a : β → Law α) (m : Law α) (f : α → Rat) :
    (mix Y p a m).mean f = p * rs Y (fun b => (a b).mean f) + remainder Y p*m.mean f := by
  rw [mix,mean,rs_append,rs_flat]
  change rs Y (fun b => ((a b).times p).mean f) + (m.times (remainder Y p)).mean f = _
  simp only [mean_times,rs_smul]

theorem mix_cases (hx : (mix Y p a m).Occurs x) :
    (∃ b ∈ Y, (a b).Occurs x) ∨ m.Occurs x := by
  obtain ⟨i,hi,rfl⟩ := hx
  rcases List.mem_append.mp hi with h|h
  · obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact .inl ⟨b,hb,j,hj,rfl⟩
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact .inr ⟨j,hj,rfl⟩

structure Mixture (Y : List β) (p : Rat) (a : β → Law α) (m : Law α) : Prop where
  positive : 0 < p
  left : ∀ b ∈ Y, (a b).Valid
  mass : 0 < remainder Y p
  right : m.Valid

namespace Mixture
variable (h : Mixture Y p a m)
include h
theorem valid : (mix Y p a m).Valid := by
  constructor
  · intro i hi
    rcases List.mem_append.mp hi with hh|hh
    · obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hh
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      exact Rat.mul_pos h.positive ((h.left _ hb).pos _ hj)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hh
      exact Rat.mul_pos h.mass (h.right.pos _ hj)
  · rw [←mean_one,mean_mix,h.right.constant,
      rs_congr (g:=fun _ => 1) (fun i hi => (h.left i hi).constant 1),rs_const,remainder]
    grind
theorem guarantees (hb : b ∈ Y) {k : α → Bool} (hk : ∀ x, (a b).Occurs x → k x=true) :
    p ≤ (mix Y p a m).event k := by
  have h1 : ∀ m : Law α, m.Valid → 0 ≤ m.event k :=
    fun _ hv => hv.lower (fun _ _ => ind_nonneg _)
  have ht := rs_ge (f:=fun i => (a i).event k) (fun i hi => h1 _ (h.left _ hi)) hb
  have hh : 1 ≤ (a b).event k := (h.left _ hb).lower (by
    intro i hi
    rw [hk _ ⟨_,hi,rfl⟩,ind_true]
    exact Rat.le_refl)
  have hs := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hh ht) (Rat.le_of_lt h.positive)
  have hr := Rat.mul_nonneg (Rat.le_of_lt h.mass) (h1 _ h.right)
  unfold event at *
  rw [mean_mix]
  grind
end Mixture
end ConstrainedForest.Law
