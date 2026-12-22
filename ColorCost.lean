import RectangleColors
/-! One color has at most the average cost, counting only the indices of its copies. -/
set_option autoImplicit false
namespace ConstrainedForest.Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c w : α → Rat)

def classList {n k : Nat} (b : Fin n → Fin k) (j : Fin k) :=
  (List.finRange n).filter (fun i => decide (b i=j))

variable {P x y c w} {a p : α} {S T : List α} {k n i j : Nat}

theorem color_partition (b : Fin n → Fin k) (p : Fin n → Rat) :
    rs (List.finRange k) (fun j => rs (classList b j) p)=rs (List.finRange n) p := by
  simp only [classList,rs_filter]
  rw [rs_swap]
  apply rs_congr
  intro i _
  rw [rs_single nodup_indices (mem_all (b i))
    (fun j _ hj => by simp [Ne.symm hj])]
  simp

theorem cheapest (b : Fin n → Fin k) (hk : 0 < k) (p : Fin n → Rat) :
    ∃ j, (k:Rat)*rs (classList b j) p ≤ rs (List.finRange n) p := by
  let f := fun j => rs (classList b j) p
  obtain ⟨j,hj⟩ := argmin_exists (w:=f) ⟨_,mem_all (⟨0,hk⟩ : Fin k)⟩
  have h : rs (List.finRange k) (fun _ => f j) ≤ rs (List.finRange k) f :=
    rs_mono (argmin_spec hj).2
  rw [rs_const,List.length_finRange] at h
  refine ⟨j,?_⟩
  rw [← color_partition b p]; exact h

theorem from_class {T B : Rat} (hk : 0 < k)
    (he : (k:Rat)*T ≤ 3*(k:Rat)*B) : T ≤ 3*B := by
  apply Rat.not_lt.mp
  intro h
  have := Rat.mul_lt_mul_of_pos_left h (Rat.natCast_pos.mpr hk)
  grind

theorem three_copies {B : Rat} (hb : 1 ≤ B) (he : (n:Rat)=3*(k:Rat)*B) : 3*k ≤ n := by
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,Rat.natCast_ofNat,he]
  have := Rat.mul_le_mul_of_nonneg_left hb
    (Rat.mul_nonneg (show (0:Rat)≤3 by decide) (show 0 ≤ (k:Rat) from Rat.natCast_nonneg))
  simpa using this
end ConstrainedForest.Rect
