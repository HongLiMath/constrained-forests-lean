import SecondAnchor
/-! Two copies of the anchors and one disjoint family of sides suffice to count all private cuts. -/
set_option autoImplicit false
namespace ConstrainedForest.ShortCover
open BSet
variable {α : Type} {n : Nat} {X Y Z : List α} {i j k : α} {G : List (Fin n)}
    {R : α → BSet (Fin n)} {x y : Fin n}


theorem Separated.count {b : Rat} (h : Separated X R G)
    (hb : ∀ Z, Subfamily X Z → (∀ i ∈ Z, ∀ j ∈ Z, i≠j → disj (R i) (R j)) →
      (Z.length:Rat) ≤ b) :
    (X.length:Rat) ≤ 2*(G.length:Rat)+b := by
  classical
  let a := fun i => decide (Paid X R G i)
  let Y := X.filter fun i => !a i
  let c := fun i => decide (Paid Y R G i)
  let Z := Y.filter fun i => !c i
  have hy : Subfamily X Y := Subfamily.filtered h.unique _
  have hz : Subfamily Y Z := Subfamily.filtered hy.unique _
  have hn : ∀ i ∈ Y, ¬Paid X R G i := by simp [Y,a]
  have hp : ∀ i ∈ Z, ¬Paid Y R G i := by simp [Z,c]
  have h1 := h.paid_count (h.unique.filter a)
    (fun _ he => (List.mem_filter.mp he).1) (fun _ he => of_decide_eq_true (List.mem_filter.mp he).2)
  have h2 := (h.restrict hy.incl hy.unique).paid_count (hy.unique.filter c)
    (fun _ he => (List.mem_filter.mp he).1) (fun _ he => of_decide_eq_true (List.mem_filter.mp he).2)
  have h3 := hb Z ⟨hz.unique,fun _ he => hy.incl _ (hz.incl _ he)⟩
    (h.unpaid_disjoint hy.incl hn hz.incl hp)
  exact (show ∀ x y z v l b g : Rat, x=y+z → z=v+l → y ≤ g → v ≤ g → l ≤ b →
    x ≤ 2*g+b by intros;grind) _ _ _ _ _ _ _ (length_parts X a) (length_parts Y c) h1 h2 h3
#print axioms Separated.count
end ConstrainedForest.ShortCover
