import LossBudget
/-! A potential carried down a nonincreasing price hierarchy. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal Planar
variable {n : Nat} {P : Mask n} {u : Table n} {L : Book n}
    {F : Mask n → Rat} {a b : Branch n → Rat}
theorem Strata.potential_sum (h : History u P L) (hn : ∀ A, 0 ≤ F A) (hz : F P = 0)
    (hs : ∀ q ∈ L, a q + rs q.kids F ≤ b q + F q.top) :
    rs L (fun q => q.p*a q) ≤ rs L (fun q => q.p*b q) := by
  let f := fun A => Strata.span A u*F A
  have hh : rs L (fun q => q.p*a q-q.p*b q) ≤ f P := by
    refine h.descend ?_ ?_
    · intro A _ ha ht
      obtain ⟨x,y,hx,hy,he⟩ := (span_spec u ha).1
      rw [show f A = 0 by unfold f; rw [← he,ht x y hx hy,Rat.zero_mul]]
      exact Rat.le_refl
    · intro q hq
      obtain ⟨_,hl,hr⟩ := h.member q hq
      have hc : rs q.kids f ≤ q.p*rs q.kids F := by
        rw [← rs_smul]
        apply rs_mono
        intro A ha
        obtain ⟨x,y,hx,hy,he⟩ := (span_spec u (hl.live _ ha)).1
        exact Rat.mul_le_mul_of_nonneg_right (by
          rw [← he]
          exact hr.close _ _ (hl.below _ ha _ hx) (hl.below _ ha _ hy)) (hn A)
      rw [show f q.top = q.p*F q.top by unfold f; rw [width h hq]]
      have he := Rat.mul_le_mul_of_nonneg_left (hs q hq) (Rat.le_of_lt hr.pos)
      rw [Rat.mul_add,Rat.mul_add] at he
      grind
  rw [rs_sub,show f P = 0 by unfold f; rw [hz,Rat.mul_zero]] at hh
  exact (show ∀ a b : Rat, a-b ≤ 0 → a ≤ b by intros; grind) _ _ hh

variable {α : Type}
theorem any_count (xs : List α) (p : α → Bool) :
    ind (xs.any p) ≤ rs xs (fun e => ind (p e)) := by
  cases he : xs.any p with
  | false => exact rs_nonneg (fun _ _ => ind_nonneg _)
  | true =>
    obtain ⟨e,hm,hh⟩ := List.any_eq_true.mp he
    have ht := rs_ge (f:=fun i => ind (p i)) (fun _ _ => ind_nonneg _) hm
    simp only [hh] at ht
    exact ht

theorem any_le {xs : List α} {p : α → Bool} {r : Rat}
    (hn : 0 ≤ r) (he : ∀ i ∈ xs, p i = true → 1 ≤ r) : ind (xs.any p) ≤ r := by
  cases hh : xs.any p with
  | false => exact hn
  | true =>
    obtain ⟨i,hi,hi'⟩ := List.any_eq_true.mp hh
    exact he i hi hi'

theorem any_mono {xs ys : List α} {p q : α → Bool}
    (h : ∀ i ∈ xs, p i = true → i ∈ ys ∧ q i = true) :
    ind (xs.any p) ≤ ind (ys.any q) := by
  apply ind_mono
  intro he
  obtain ⟨a,ha,ha'⟩ := List.any_eq_true.mp he
  exact List.any_eq_true.mpr ⟨a,h a ha ha'⟩
end ConstrainedForest
