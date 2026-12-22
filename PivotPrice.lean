import BoxPivot
/-! Price comparison for a split, including arbitrarily many points with the pivot abscissa. -/
set_option autoImplicit false
namespace ConstrainedForest.Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c w : α → Rat)

variable {P x y c w} {a p : α} {S T : List α} {k n i j : Nat}

variable {R : List Box} {W : Window} {B : Box} {F : Table α}

theorem split_charge (hc : ∀ p ∈ S, 0 ≤ c p) (hp : p ∈ S) (x : α → Nat) (W : Window) :
    c p + (rs (S.filter (live x (before x W p))) c +
      rs (S.filter (live x (after x W p))) c) ≤ rs S c := by
  let g := fun i => ind (decide (x i=x p))*c i
  have he : c p ≤ rs S g := by
    have hu := rs_ge (f:=g) (fun _ hi => Rat.mul_nonneg (ind_nonneg _) (hc _ hi)) hp
    simpa [g] using hu
  have hl : rs S g + (rs (S.filter (live x (before x W p))) c +
      rs (S.filter (live x (after x W p))) c) ≤ rs S c := by
    rw [rs_filter,rs_filter,← rs_add,← rs_add]
    apply rs_mono
    intro i hi
    have := hc _ hi
    simp only [g,live,before,after,ind,decide_eq_true_eq]
    split <;> split <;> split <;> first | omega | grind
  exact Rat.le_trans (Rat.add_le_add_right.mpr he) hl

theorem win [DecidableEq α] (hm : S ∈ options P x F W) (hs : Feasible P x y R W S)
    (c : α → Rat) : Feasible P x y R W (optimum P x y c R F W) ∧
      rs (optimum P x y c R F W) c ≤ rs S c := by
  have h := List.mem_filter.mpr ⟨hm,valid_iff.mpr hs⟩
  obtain ⟨U,hu⟩ := argmin_exists (w:=fun T => rs T c) ⟨S,h⟩
  obtain ⟨ht,hh⟩ := argmin_spec hu
  rw [optimum,hu,Option.getD_some]
  exact ⟨valid_iff.mp (List.mem_filter.mp ht).2,hh _ h⟩

theorem upper [DecidableEq α] (hm : S ∈ options P x F W) (hs : Feasible P x y R W S)
    (h : rs S c ≤ rs T c) : Feasible P x y R W (optimum P x y c R F W) ∧
      rs (optimum P x y c R F W) c ≤ rs T c :=
  ⟨(win hm hs c).1,Rat.le_trans (win hm hs c).2 h⟩
end ConstrainedForest.Rect
