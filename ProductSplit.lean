import MarkTotals
/-! Avoiding all sources. A single crossing of the half-unit threshold suffices to split the product. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
open Kruskal
variable {α β : Type} {X Y : List α} {w : α → Rat} {c : Rat} {m : α → Law β}


theorem mult_append (X Y : List α) (w : α → Rat) :
    mult (X++Y) w=mult X w*mult Y w := by
  induction X with
  | nil => simp [mult]
  | cons x X ih => rw [List.cons_append,mult,mult,ih,Rat.mul_assoc]

theorem union_avoid (hn : Nonnegative X w) (hu : ∀ x ∈ X, w x ≤ 1) :
    1-rs X w ≤ mult X (fun x => 1-w x) := by
  induction X with
  | nil => rw [rs_nil,mult];decide +kernel
  | cons x X ih =>
    have hx := hn _ List.mem_cons_self
    have hy := hu _ List.mem_cons_self
    have ht : Nonnegative X w := fun _ he => hn _ (List.mem_cons_of_mem _ he)
    have hs := ih ht (fun _ he => hu _ (List.mem_cons_of_mem _ he))
    rw [rs_cons,mult]
    have hv := Rat.mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 1-w x from (show ∀ a : Rat, a ≤ 1 → 0 ≤ 1-a by intros;grind) _ hy)
    apply Rat.le_trans _ hv
    exact (show ∀ a b : Rat, 0 ≤ a*b → 1-(a+b) ≤ (1-a)*(1-b) by intros;grind) _ _
      (Rat.mul_nonneg hx (rs_nonneg ht))

theorem cut_half (hh : 1 < 2*rs X w) :
    ∃ U x V, X=U++x::V ∧ 2*rs V w ≤ 1 ∧ 1 < 2*(w x+rs V w) := by
  induction X with
  | nil => rw [rs_nil] at hh;grind
  | cons x X ih =>
    rw [rs_cons] at hh
    by_cases hg : 2*rs X w ≤ 1
    · exact ⟨[],x,X,rfl,hg,hh⟩
    obtain ⟨U,u,V,he,hm,hs⟩ := ih (Rat.not_le.mp hg)
    exact ⟨x::U,u,V,by rw [he,List.cons_append],hm,hs⟩
end ConstrainedForest.Law
