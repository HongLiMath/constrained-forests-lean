import PayDeletion
/-! Deleting a prefix color and restoring a feasible forest. The other edge prices are not discounted. -/
set_option autoImplicit false
namespace ConstrainedForest.Restore
open BSet FG
variable {n : Nat} (V : List (Fin n)) (T S C : Graph (Fin n))
    {d : BSet (Fin n) → Bool} (hd : Proper d) (p v : Edge (Fin n) → Rat)

def byColor := save T S hd v (colorSet V T S C d p)

variable {V T S C hd p v} {q : Nat} {D : Graph (Fin n)}

theorem deletion_arithmetic {a b c l r z : Rat} (hn : 0 ≤ z)
    (hm : a ≤ z*b) (hp : b ≤ c) (hs : 3*l+c ≤ 3*r) :
    3*z*l+a ≤ 3*z*r := by
  have := Rat.mul_le_mul_of_nonneg_left hp hn
  have := Rat.mul_le_mul_of_nonneg_left hs hn
  grind

theorem delete_color (hd : Proper d) (h : Palette V T S C d q) (hc : C.Nodup)
    (hp : ∀ i ∈ C, 0 ≤ p i) (hv : ∀ i ∈ T, 0 ≤ v i) (hle : ∀ i ∈ C, p i ≤ v i) :
    let U := byColor V T S C hd p v
    InSet T U ∧ (∀ X, Stable S X → Stable U X → d X=false) ∧
      3*(q:Rat)*rs U v + rs C p ≤ 3*(q:Rat)*rs T v := by
  let D := colorSet V T S C d p
  have ht : Subfamily C D := Subfamily.filtered hc _
  have hs : Subfamily T D := ⟨ht.unique,fun _ hi => h.space _ (ht.incl _ hi)⟩
  have hf : ∀ X, d X=true → Stable S X → Stable (remaining T D) X → 3 ≤ width D X := by
    intro X hx h1 h2
    apply h.at_least_three h1 _ hx
    intro i hi he
    by_cases hu : i ∈ D
    · exact hu
    · exact False.elim (he (h2 _ (List.mem_filter.mpr ⟨hi,by simp [hu]⟩)))
  obtain ⟨h1,h2,h3⟩ := restore_cost hd hs hv hf
  have hl : rs D p ≤ rs D v := rs_mono fun _ hi => hle _ (ht.incl _ hi)
  exact ⟨h1,h2,deletion_arithmetic Rat.natCast_nonneg (h.mass hp) hl h3⟩

#print axioms delete_color
end ConstrainedForest.Restore
