import ProductSplit
/-! A quantitative avoidance inequality with a linear dependence on the least individual avoidance. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
open Kruskal
variable {α β : Type} {X Y : List α} {w : α → Rat} {c : Rat} {m : α → Law β}


theorem three_factors {x y z : Rat} (hx : 2 ≤ 5*x) (hy : c ≤ y) (hz : 1 ≤ 2*z)
    (hc : 0 ≤ c) : c ≤ 5*(x*(y*z)) := by
  have hn : 0 ≤ y := Rat.le_trans hc hy
  have hp : 0 ≤ z := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hx (Rat.mul_nonneg hn hp)
  have h2 := Rat.mul_le_mul_of_nonneg_left hz hn
  grind

theorem spread_lower (hn : Nonnegative X w) (hu : ∀ x ∈ X, w x ≤ 1-c)
    (hc : 0 ≤ c) (hs : c ≤ 1) (ht : 10*rs X w ≤ 11) :
    c ≤ 5*mult X (fun x => 1-w x) := by
  have hf : ∀ x ∈ X, w x ≤ 1 := fun x hx => Rat.le_trans (hu _ hx)
    ((show ∀ a : Rat, 0 ≤ a → 1-a ≤ 1 by intros;grind) _ hc)
  by_cases hh : 2*rs X w ≤ 1
  · exact (show ∀ x u p : Rat, 2*x ≤ 1 → u ≤ 1 → 1-x ≤ p → u ≤ 5*p by intros;grind)
      _ _ _ hh hs (union_avoid hn hf)
  obtain ⟨U,x,V,rfl,hw,he⟩ := cut_half (Rat.not_le.mp hh)
  rw [mult_append,mult]
  rw [rs_append,rs_cons] at ht
  have h1 := union_avoid (X:=U) (w:=w) (fun _ h => hn _ (List.mem_append_left _ h))
    (fun _ h => hf _ (List.mem_append_left _ h))
  have hv : InSet (U++x::V) V := fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have h2 := union_avoid (X:=V) (w:=w) (fun _ h => hn _ (hv _ h)) (fun _ h => hf _ (hv _ h))
  apply three_factors _ _ _ hc
  · exact (show ∀ a p s : Rat, 1-a ≤ p → 1 < 2*s → 10*(a+s) ≤ 11 → 2 ≤ 5*p by
      intros;grind) _ _ _ h1 he ht
  · have hx := hu x (List.mem_append_right _ List.mem_cons_self)
    grind
  · grind
#print axioms spread_lower
end ConstrainedForest.Law
