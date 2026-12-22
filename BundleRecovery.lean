import BundleWeights
/-! Restore original occurrences after solving on distinct keys. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α β : Type} [DecidableEq β] {ys : List β} {w : β → Rat} {m : Law (List β)}
theorem Capacity.positive (h : Capacity ys w m) (hm : m.Valid) (hd : ys.Nodup)
    {i : Outcome (List β)} (hi : i ∈ m) {b : β} (hb : b ∈ i.val) : b ∈ ys ∧ 0 < w b := by
  let f := fun x => ind (decide (x=b))
  have hn : ∀ t : List β, Nonnegative t f := fun _ _ _ => ind_nonneg _
  have hr := rs_ge (f:=fun j : Outcome (List β) => j.prob*rs j.val f)
    (fun j hj => Rat.mul_nonneg (hm.nonneg hj) (rs_nonneg (hn _))) hi
  have he := Rat.le_trans hr (h f (hn _))
  have ht := rs_ge (hn i.val) hb
  have hp : 0 < i.prob*rs i.val f := Rat.mul_pos (hm.pos _ hi)
    (lt_le (show 0 < f b by simp [f]; decide +kernel) ht)
  have hw := lt_le hp he
  by_cases hh : b ∈ ys
  · refine ⟨hh,?_⟩
    rw [rs_single hd hh (fun x _ hx => by simp [f,hx])] at hw
    simpa [f] using hw
  · rw [rs_eq_zero (fun x hx => by
      have he : x ≠ b := by rintro rfl; contradiction
      simp [f,he])] at hw
    exact False.elim (Rat.not_lt.mpr Rat.le_refl hw)

namespace Bundle
variable {p : α → β} {xs : List α} {r : α → Rat} {s : Rat} (z : α)
def restore (p : α → β) (xs : List α) (r : α → Rat) (m : Law (List β)) :=
  m.bind (fun t => Law.realize t (splitLaw p xs r) z)

structure Restorable (p : α → β) (xs : List α) (r : α → Rat) (m : Law (List β)) : Prop where
  valid : m.Valid
  nonneg : Nonnegative xs r
  active : ∀ i ∈ m, ∀ b ∈ i.val, 0 < weight p xs r b

theorem restorable (h : Capacity (keys p xs) (fun b => s*weight p xs r b) m)
    (hm : m.Valid) (hn : Nonnegative xs r) : Restorable p xs r m := by
  refine ⟨hm,hn,?_⟩
  intro i hi b hb
  have hp := (h.positive hm (distinct _ _) hi hb).2
  have ht := nonneg p hn b
  apply Classical.byContradiction
  intro hh
  rw [Rat.le_antisymm (Rat.not_lt.mp hh) ht,Rat.mul_zero] at hp
  exact Rat.not_lt.mpr Rat.le_refl hp

namespace Restorable
variable (h : Restorable p xs r m)
include h
theorem correct : (restore z p xs r m).Valid :=
  h.valid.bind (fun _ _ => Law.valid_realize _ _ _)

theorem expected (f : α → Rat) :
    (restore z p xs r m).mean (fun t => rs t f) =
      m.mean (fun t => rs t (fun b => (splitLaw p xs r b).mean f)) := by
  rw [restore,Law.mean_bind]
  exact Law.mean_congr fun i hi => Law.mean_realize
    (fun b hb => Bundle.valid p h.nonneg (h.active i hi b hb)) z f

theorem capacity (hc : Capacity (keys p xs) (fun b => s*weight p xs r b) m) :
    Capacity xs (fun i => s*r i) (restore z p xs r m) := by
  intro f hf
  rw [h.expected]
  have hn : Nonnegative (keys p xs) (fun b => (splitLaw p xs r b).mean f) := by
    intro b _
    change 0 ≤ (splitLaw p xs r b).mean f
    rw [splitLaw,Law.proportional_mean (group_nn p h.nonneg b)]
    by_cases hb : 0 < weight p xs r b
    · exact Rat.mul_nonneg (Rat.le_of_lt (inv_pos hb)) (rs_nonneg fun _ hi =>
        Rat.mul_nonneg (group_nn p h.nonneg b _ hi) (group_nn p hf b _ hi))
    · have ht := Rat.le_antisymm (Rat.not_lt.mp hb) (Bundle.nonneg p h.nonneg b)
      unfold weight at ht
      rw [ht,show (1:Rat)/0=0 by decide +kernel,Rat.zero_mul]
      exact Rat.le_refl
  have ht := hc _ hn
  simp only [Rat.mul_assoc,rs_smul,split_sum p h.nonneg] at ht ⊢
  exact ht
end Restorable
end Bundle
end ConstrainedForest
