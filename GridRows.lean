import Incompat
/-! Validity through discretization. There is a common loss bound even
for the one-part case of the third family. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
variable (I : Instance)

theorem coef_le_rhs {r : I.Row} (h : I.PaperRow r) (e : Fin I.m) :
    r.coeff e ≤ r.rhs := by
  cases h with
  | cut S _ => exact bit_le _
  | triple P => exact Nat.le_trans (bit_le _) (by decide : 1 ≤ 2)
  | @incompat l P hl =>
    have hh : P.num e ≤ l := by
      unfold Packing.num
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]; exact Nat.le_refl _)
    change P.coef e ≤ 2*l
    unfold Packing.coef
    omega

def gridPoint (x : I.Point) : I.Point := fun e => gridVal (I.N:Rat) (I.m:Rat) (x e)

theorem grid_pos : 0 < gridQ (I.N:Rat) - (I.m:Rat) := by
  have hn : 2 ≤ (I.N:Rat) :=
    Rat.natCast_le_natCast.mpr (show 2 ≤ I.N by unfold N; omega)
  have hm : (I.m:Rat) ≤ (I.N:Rat) := Rat.natCast_le_natCast.mpr (by unfold N; omega)
  have hi := Rat.mul_inv_cancel (I.N:Rat) (by have := I.size_pos; grind)
  exact (grid_constants hn Rat.natCast_nonneg hm hi).1

theorem gridQ_pos : 0 < gridQ (I.N:Rat) := by
  have := I.grid_pos
  have := Rat.natCast_nonneg (a:=I.m)
  grind

theorem grid_nonneg {x : I.Point} (h : ∀ e, 0 ≤ x e) (e : Fin I.m) :
    0 ≤ I.gridPoint x e := by
  have h0 := Rat.mul_nonneg (Rat.le_of_lt I.gridQ_pos) (h e)
  have h1 := Rat.le_floor_iff.mpr (show ((0:Int):Rat) ≤ gridQ (I.N:Rat)*x e by
    rw [Rat.intCast_zero]; exact h0)
  have h2 := Rat.intCast_nonneg.mpr h1
  have hd := I.grid_pos
  apply Rat.le_of_mul_le_mul_right _ hd
  unfold gridPoint gridVal
  rw [Rat.div_mul_cancel (by grind : gridQ (I.N:Rat)-(I.m:Rat) ≠ 0)]
  grind

theorem grid_lower (x : I.Point) (e : Fin I.m) :
    2*gridQ (I.N:Rat)*x e-2 ≤ I.gridPoint x e*(gridQ (I.N:Rat)-(I.m:Rat)) := by
  have h1 := Rat.lt_floor_add_one (gridQ (I.N:Rat)*x e)
  rw [Rat.intCast_add,Rat.intCast_one] at h1
  have hd := I.grid_pos
  unfold gridPoint gridVal
  rw [Rat.div_mul_cancel (by grind : gridQ (I.N:Rat)-(I.m:Rat) ≠ 0)]
  grind

theorem row_round {r : I.Row} (hr : I.PaperRow r)
    (x : I.Point) (hx : (r.rhs:Rat) ≤ r.dot x) :
    2*(r.rhs:Rat) ≤ r.dot (I.gridPoint x) := by
  let q := gridQ (I.N:Rat)
  have hper : ∀ e, 2*q*(x e*(r.coeff e:Rat))-2*(r.rhs:Rat) ≤
      I.gridPoint x e*(r.coeff e:Rat)*(q-(I.m:Rat)) := by
    intro e
    have h := Rat.mul_le_mul_of_nonneg_right (I.grid_lower x e)
      (Rat.natCast_nonneg (a:=r.coeff e))
    have hl := Rat.natCast_le_natCast.mpr (I.coef_le_rhs hr e)
    unfold q
    grind
  have hs := rs_mono_fin hper
  rw [rs_sub,rs_smul,rs_const,List.length_finRange,rs_mul] at hs
  have hq : 0 < q := I.gridQ_pos
  have h0 := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*q by grind)
  apply Rat.le_of_mul_le_mul_right _ I.grid_pos
  unfold Row.dot at h0 ⊢
  change 2*(r.rhs:Rat)*(q-(I.m:Rat)) ≤ _ * (q-(I.m:Rat))
  grind

theorem row_lift_grid {r : I.Row} (hr : I.PaperRow r)
    {x : I.Point} {a : Rat} (ha : 1 ≤ a)
    (h : r.dot (fun e => I.gridPoint x e * a) < 2*(r.rhs:Rat)) :
    r.violated x := by
  have hscale : r.dot (fun e => I.gridPoint x e * a) = r.dot (I.gridPoint x)*a := by
    unfold Row.dot
    rw [← rs_mul]
    apply rs_congr
    intro e _
    grind
  rw [hscale] at h
  unfold Row.violated
  apply Classical.byContradiction
  intro hno
  have h2 := I.row_round hr x (by grind)
  have h3 := Rat.natCast_nonneg (a:=r.rhs)
  have h4 := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ r.dot (I.gridPoint x) by grind)
  grind

theorem grid_multiple (x : I.Point) (e : Fin I.m) :
    I.gridPoint x e*(gridQ (I.N:Rat)-(I.m:Rat)) =
      2*((gridQ (I.N:Rat)*x e).floor:Rat) := by
  have h := I.grid_pos
  exact Rat.div_mul_cancel (by grind)

end ConstrainedForest.Instance
