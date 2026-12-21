import Primitive
/-! Summing the occupied bins only. Large gaps in the input
exponents do not lead to an enumeration of empty bins. -/
set_option autoImplicit false
namespace ConstrainedForest

theorem rs_parts {α : Type} (xs : List α) (p : α → Bool) (f : α → Rat) :
    rs xs f = rs (xs.filter p) f + rs (xs.filter fun a => !p a) f := by
  rw [rs_filter,rs_filter,← rs_add]
  apply rs_congr
  intro a _
  cases p a <;> simp
theorem filter_drops {α : Type} {xs : List α} {p : α → Bool} {x : α}
    (hx : x ∈ xs) (he : p x = true) : (xs.filter fun a => !p a).length < xs.length := by
  have ht := (List.filter_append_perm p xs).length_eq
  have hp := List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,he⟩)
  rw [List.length_append] at ht; omega

namespace Rounding
variable {q : Phase} {xs : List Rat}
theorem top_bin (hne : xs ≠ []) : ∃ p ∈ xs, ∀ a ∈ xs, bin a ≤ bin p := by
  obtain ⟨p,hp⟩ := argmin_exists (w:=fun a => -((bin a):Rat)) (List.exists_mem_of_ne_nil xs hne)
  obtain ⟨hx,hm⟩ := argmin_spec hp
  refine ⟨p,hx,?_⟩
  intro a ha
  have aux : ∀ a b : Rat, -b ≤ -a → a ≤ b := by intros; grind
  exact Rat.intCast_le_intCast.mp (aux _ _ (hm _ ha))

namespace GridPrices
variable (h : GridPrices q xs)
include h
theorem single_sum {j k : Int} (hj : ∀ p ∈ xs, bin p = j) (hk : (resolution q j : Int) ≤ k) :
    rs xs id ≤ twoZ (j+k+1) := by
  have hu : ∀ p ∈ xs, id p ≤ 2*twoZ j := by
    intro p hp
    have := (h.price p hp).data.range.2
    rw [hj p hp] at this
    exact this
  have hb := rs_mono hu
  rw [rs_const] at hb
  have hn := Rat.le_trans (h.size hj) (twoZ_mono hk)
  have he := Rat.mul_le_mul_of_nonneg_right hn
    (Rat.le_of_lt (Rat.mul_pos (by decide +kernel : (0:Rat)<2) (twoZ_pos j)))
  rw [twoZ_succ,twoZ_add]
  rw [(show ∀ a b : Rat, a*(2*b) = 2*(b*a) by intros; grind) (twoZ k)] at he
  exact Rat.le_trans hb he

theorem series {j k : Int} (hb : ∀ p ∈ xs, bin p ≤ j)
    (he : ∀ p ∈ xs, (resolution q (bin p) : Int) ≤ k) : rs xs id ≤ twoZ (j+k+2) := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs j with
  | ind n ih =>
    by_cases hne : xs = []
    · subst xs; exact Rat.le_of_lt (twoZ_pos _)
    obtain ⟨p,hp,ht⟩ := top_bin hne
    let f := fun a => decide (bin a = bin p)
    let g := fun a => !f a
    have h1 := (h.filtered f).single_sum (j:=bin p)
      (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2) (he _ hp)
    have hg : (xs.filter g).length < n := hn ▸ filter_drops (p:=f) hp (decide_eq_true rfl)
    have h2 : rs (xs.filter g) id ≤ twoZ (bin p-1+k+2) := by
      apply ih _ hg (h.filtered g) (j:=bin p-1) _ _ rfl
      · intro a ha
        obtain ⟨ha,hg⟩ := List.mem_filter.mp ha
        have := ht a ha
        have hn : bin a ≠ bin p := by simpa [g,f] using hg
        omega
      · exact fun a ha => he a (List.mem_filter.mp ha).1
    rw [rs_parts xs f]
    apply Rat.le_trans (price_add h1 h2)
    rw [show bin p-1+k+2 = bin p+k+1 by omega,
      show ∀ r : Rat, r+r=2*r by intros; grind,← twoZ_succ]
    exact twoZ_mono (by have := hb p hp; omega)
end GridPrices
end Rounding
end ConstrainedForest
