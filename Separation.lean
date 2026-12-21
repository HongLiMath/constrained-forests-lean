import Projection
/-! A violated original row yields the very Rejection record used by
the termination proof in Main.lean. The cut coefficients, the clipped
mass and the distance potential are evaluated on actual graph vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ConstrainedForest

theorem cast_sum_nat {α : Type} (xs : List α) (f : α → Nat) :
    ((xs.map f).sum : Rat) = rs xs (fun x => (f x:Rat)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.sum_cons,Rat.natCast_add,ih,rs_cons]

theorem norm_sq_map {α : Type} (xs : List α) (f : α → Rat) :
    normSq (xs.map f) = rs xs (fun e => f e*f e) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,normSq,ih,rs_cons]

namespace Instance.Row
variable {I : Instance} (r : I.Row)

def asList : List Rat := (List.finRange I.m).map (fun e => (r.coeff e:Rat))

def isCap (g : Rat) (v : I.Point) (e : Fin I.m) : Bool :=
  decide (1 < (10+g)*v e/10)

def satAt (g : Rat) (v : I.Point) (e : Fin I.m) : Nat :=
  if isCap g v e then r.coeff e else 0
def capAt (g : Rat) (v : I.Point) (e : Fin I.m) : Rat :=
  if isCap g v e then v e*(r.coeff e:Rat) else 0
def partAt (g : Rat) (v : I.Point) (e : Fin I.m) : Rat :=
  if isCap g v e then 0 else v e*(r.coeff e:Rat)
def sat (g : Rat) (v : I.Point) : Nat := ((List.finRange I.m).map (r.satAt g v)).sum
def capSum (g : Rat) (v : I.Point) : Rat := rs (List.finRange I.m) (r.capAt g v)
def partSum (g : Rat) (v : I.Point) : Rat := rs (List.finRange I.m) (r.partAt g v)

theorem split_dot (g : Rat) (v : I.Point) :
    r.dot v = r.capSum g v + r.partSum g v := by
  unfold dot capSum partSum
  rw [← rs_add]
  apply rs_congr
  intro e _
  unfold capAt partAt
  split <;> simp

theorem cap_upper {v : I.Point} (hv : I.inBox v) (g : Rat) :
    r.capSum g v ≤ (r.sat g v:Rat) := by
  unfold sat capSum
  rw [cast_sum_nat]
  apply rs_mono_fin
  intro e
  have h := Rat.mul_le_mul_of_nonneg_right (hv e).2 (Rat.natCast_nonneg (a:=r.coeff e))
  unfold capAt satAt
  split
  · rwa [Rat.one_mul] at h
  · exact Rat.le_refl

theorem part_nonneg {v : I.Point} (hv : I.inBox v) (g : Rat) :
    0 ≤ r.partSum g v := by
  apply rs_nonneg
  intro e _
  unfold partAt
  split
  · exact Rat.le_refl
  · exact Rat.mul_nonneg (hv e).1 Rat.natCast_nonneg

theorem clipped_dot (v : I.Point) (g : Rat) :
    10*r.dot (I.clipped g v) = 10*(r.sat g v:Rat)+(10+g)*r.partSum g v := by
  unfold dot sat partSum
  rw [cast_sum_nat,← rs_smul,← rs_smul,← rs_smul,← rs_add]
  apply rs_congr
  intro e _
  have hx : (10+g)*v e/10*10 = (10+g)*v e :=
    Rat.div_mul_cancel (by decide +kernel : (10:Rat) ≠ 0)
  have hmul := congrArg (fun x : Rat => x*(r.coeff e:Rat)) hx
  unfold clipped clip satAt partAt isCap
  by_cases he : (10+g)*v e/10 ≤ 1
  · have hn : ¬1 < (10+g)*v e/10 := by grind
    simp [he,hn]
    grind
  · have hn : 1 < (10+g)*v e/10 := by grind
    simp [he,hn]

theorem coeffs : ∀ a ∈ r.asList, 0 ≤ a ∧ a ≤ 4 := by
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr (r.small e)⟩

theorem dimension : (r.asList.length:Rat) = (I.m:Rat) := by simp [asList]

theorem nonempty {F : I.Edges} (hf : I.feasible F) (hr : r.Valid) : 0 < (I.m:Rat) := by
  have h0 := hr F hf
  have hp := Rat.natCast_pos.mpr r.positive
  apply Rat.natCast_pos.mpr
  by_cases h : I.m = 0
  · have he : List.finRange I.m = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_finRange,h])
    rw [dot,he,rs_nil] at h0
    grind
  · omega

def move (v : I.Point) (step : Rat) : I.Point := fun e => v e + step*(r.coeff e:Rat)
def stepLen (I : Instance) (g : Rat) : Rat := margin g/(16*(I.m:Rat))
def update (b g : Rat) (v : I.Point) : I.Point :=
  I.project b (r.move v (stepLen I g))

theorem move_distance (v u : I.Point) (t : Rat) :
    I.distSq (r.move v t) u =
      I.distSq v u - 2*t*(r.dot u-r.dot v)+t*t*normSq r.asList := by
  unfold distSq dot asList
  rw [norm_sq_map,← rs_sub,← rs_smul,← rs_smul,← rs_sub,← rs_add]
  apply rs_congr
  intro e _
  unfold move
  grind

theorem projected {b : Rat} (hb : 0 ≤ b) (v u : I.Point)
    (hu : I.inside b u) (g : Rat) :
    I.distSq (r.update b g v) u ≤ I.distSq v u - 2*stepLen I g*(r.dot u-r.dot v) +
      stepLen I g*stepLen I g*normSq r.asList := by
  unfold update
  rw [← r.move_distance]
  exact I.project_distance hb _ _ hu

/-- The violation is checked on the original clipped point, not the grid. -/
theorem rejection {F : I.Edges} {v : I.Point} {b g : Rat}
    (hf : I.feasible F) (hc : I.cost F ≤ b) (hv : I.inBox v)
    (hr : r.Valid) (viol : r.violated (I.clipped g v)) :
    I.inside b (r.update b g v) ∧
      Nonempty (Rejection g (I.m:Rat) (I.distSq v (I.integral F))
        (I.distSq (r.update b g v) (I.integral F))) := by
  have hb := Rat.le_trans (I.cost_nonneg F) hc
  have hm := r.nonempty hf hr
  have hs : 16*(I.m:Rat)*stepLen I g = margin g := by
    rw [Rat.mul_comm,stepLen,Rat.div_mul_cancel (by grind : 16*(I.m:Rat) ≠ 0)]
  have hviol : 10*(r.sat g v:Rat)+(10+g)*r.partSum g v < 10*(r.rhs:Rat) := by
    rw [← r.clipped_dot]
    exact Rat.mul_lt_mul_of_pos_left viol (by decide +kernel)
  have hp := r.projected hb v _ (I.integral_inside b F hc) g
  rw [r.split_dot g v] at hp
  exact ⟨I.project_inside hb _,⟨⟨r.asList,r.dimension,r.coeffs,r.sat g v,r.rhs,
    r.capSum g v,r.partSum g v,r.dot (I.integral F),stepLen I g,
    r.cap_upper hv g,r.part_nonneg hv g,hviol,hr F hf,hs,hp⟩⟩⟩

end Instance.Row
end ConstrainedForest
