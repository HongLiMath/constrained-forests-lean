import Pitch
/-! Distinct unscaled prices differ by at least one step of the
finer grid, also across a dyadic boundary. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding
theorem digit_distance {i j : Int} {h : Rat} (hh : 0 < h)
    (ht : (i:Rat)*h < (j:Rat)*h) : (i:Rat)*h+h ≤ (j:Rat)*h := by
  have hl := Rat.intCast_lt_intCast.mp ((Rat.mul_lt_mul_right hh).mp ht)
  have he := Rat.intCast_le_intCast.mpr (show i+1 ≤ j by omega)
  have hr := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt hh)
  rwa [Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.one_mul] at hr

theorem raw_gap {p q v : Rat} {k : Nat} (hp : 0 < p) (hle : p ≤ q)
    (ht : raw k v p < raw k v q) : raw k v p + pitch k p ≤ raw k v q := by
  obtain ⟨j,_,he⟩ := twoZ_ratio (decade_mono hp hle)
  have hh : raw k v q = ((digit k v q * (j:Int):Int):Rat)*pitch k p := by
    rw [Rat.intCast_mul,Rat.intCast_natCast]
    unfold raw pitch baseTwo
    rw [he]
    grind
  rw [hh] at ht ⊢
  exact digit_distance (pitch_pos k p) ht

theorem raw_mean {ds : Mesh} {xs : List Rat} (h : Part 0 1 xs ds)
    {k : Nat} {p : Rat} (hp : pivot (p/pitch k p) ∈ xs) :
    area ds (fun v => raw k v p) = p := by
  unfold raw digit
  rw [area_mul,floor_mean h hp,Rat.div_mul_cancel (Rat.ne_of_gt (pitch_pos _ _))]
end ConstrainedForest.Rounding
