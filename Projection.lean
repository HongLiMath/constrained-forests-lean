import GridRows
import Threshold
/-! Rational projection onto the box intersected with one budget halfspace.
Projection and its distance estimate are proved here from pointwise algebra. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ConstrainedForest.Instance
variable (I : Instance)

def inBox (v : I.Point) : Prop := ∀ e, 0 ≤ v e ∧ v e ≤ 1
def inside (b : Rat) (v : I.Point) : Prop := I.inBox v ∧ I.weight v ≤ b

theorem weight_rs (v : I.Point) :
    I.weight v = rs (List.finRange I.m) (fun e => I.price e*v e) := rfl

theorem integral_cost (F : I.Edges) : I.weight (I.integral F) = I.cost F := by
  rw [weight_rs,cost_sum]
  apply rs_congr
  intro e _
  exact Rat.mul_comm _ _

theorem integral_inside (b : Rat) (F : I.Edges) (hf : I.cost F ≤ b) :
    I.inside b (I.integral F) :=
  ⟨fun _ => ⟨ind_nonneg _,ind_le _⟩, (I.integral_cost F) ▸ hf⟩

theorem zero_inside {b : Rat} (hb : 0 ≤ b) : I.inside b (fun _ => 0) := by
  refine ⟨fun _ => ⟨Rat.le_refl,(by decide +kernel : (0:Rat) ≤ 1)⟩,?_⟩
  simpa [weight_rs] using hb

theorem clipped_inside {v : I.Point} {g b : Rat} (hg : 0 < g) (hv : I.inside b v) :
    I.inBox (I.clipped g v) := by
  intro e
  constructor
  · exact (clip_bound hg (hv.1 e).1).1
  · unfold clipped clip
    split <;> grind

def shifted (z : I.Point) (t : Rat) : I.Point := fun e => box (z e-t*I.price e)
def usage (z : I.Point) (t : Rat) : Rat := I.weight (I.shifted z t)
def breakpoints (z : I.Point) : List Rat :=
  ((List.finRange I.m).map (fun e => (z e-0)/I.price e)) ++
  ((List.finRange I.m).map (fun e => (z e-1)/I.price e))

theorem break_length (z : I.Point) : (I.breakpoints z).length = 2*I.m := by
  simp [breakpoints]
  omega

theorem break_low (z : I.Point) (e : Fin I.m) : (z e-0)/I.price e ∈ I.breakpoints z := by
  apply List.mem_append.mpr
  exact Or.inl (List.mem_map.mpr ⟨e,mem_all e,rfl⟩)
theorem break_high (z : I.Point) (e : Fin I.m) : (z e-1)/I.price e ∈ I.breakpoints z := by
  apply List.mem_append.mpr
  exact Or.inr (List.mem_map.mpr ⟨e,mem_all e,rfl⟩)

theorem top_zero (z : I.Point) : I.usage z (topValue (I.breakpoints z)) = 0 := by
  unfold usage
  rw [weight_rs]
  apply rs_eq_zero
  intro e _
  by_cases hc : I.price e = 0
  · rw [hc,Rat.zero_mul]
  · have he := (top_spec (I.breakpoints z)).2 _ (I.break_low z e)
    have hh := Rat.mul_le_mul_of_nonneg_right he (I.nonneg e)
    rw [Rat.div_mul_cancel hc] at hh
    unfold shifted
    rw [box_zero (by grind : z e - topValue (I.breakpoints z)*I.price e ≤ 0),Rat.mul_zero]

theorem usage_affine (z : I.Point) {l r a : Rat} (hlr : l ≤ r)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (h : ∀ t ∈ I.breakpoints z, outside l r t) :
    I.usage z (blend l r a) = blend (I.usage z l) (I.usage z r) a := by
  unfold usage
  rw [weight_rs,weight_rs,weight_rs]
  conv => rhs; unfold blend
  rw [← rs_smul,← rs_smul,← rs_add]
  apply rs_congr
  intro e _
  unfold shifted
  rw [blend_box (I.nonneg e) hlr ha ha' (h _ (I.break_low z e)) (h _ (I.break_high z e))]
  unfold blend
  grind

def multiplier (b : Rat) (z : I.Point) : Rat :=
  if I.usage z 0 ≤ b then 0
  else
    let breaks := I.breakpoints z
    let w := narrow (I.usage z) b breaks 0 (topValue breaks)
    blend w.1 w.2 ((I.usage z w.1-b)/(I.usage z w.1-I.usage z w.2))

theorem multiplier_spec (z : I.Point) {b : Rat} (hb : 0 ≤ b) :
    0 ≤ I.multiplier b z ∧ I.usage z (I.multiplier b z) ≤ b ∧
    (I.multiplier b z = 0 ∨ I.usage z (I.multiplier b z) = b) := by
  unfold multiplier
  split
  next h => exact ⟨Rat.le_refl,h,Or.inl rfl⟩
  next h =>
    let ts := I.breakpoints z
    let w := narrow (I.usage z) b ts 0 (topValue ts)
    have spec : Bracket (I.usage z) b 0 (topValue ts) ts w :=
      narrow_spec ts (top_spec ts).1 (by grind) (by unfold ts; rw [I.top_zero]; exact hb)
    let a := (I.usage z w.1-b)/(I.usage z w.1-I.usage z w.2)
    obtain ⟨h₁,h₂,he⟩ := blend_exact spec.above spec.below
    have hu : I.usage z (blend w.1 w.2 a) = b :=
      (I.usage_affine z spec.ordered h₁ h₂ spec.clear).trans he
    exact ⟨Rat.le_trans spec.left (blend_between h₁ h₂ spec.ordered).1,
      (show I.usage z (blend w.1 w.2 a) ≤ b by rw [hu]; exact Rat.le_refl), Or.inr hu⟩

def project (b : Rat) (z : I.Point) : I.Point := I.shifted z (I.multiplier b z)
def distSq (v u : I.Point) : Rat :=
  rs (List.finRange I.m) (fun e => (v e-u e)*(v e-u e))

theorem project_inside {b : Rat} (hb : 0 ≤ b) (z : I.Point) :
    I.inside b (I.project b z) :=
  ⟨fun _ => box_bounds _,(I.multiplier_spec z hb).2.1⟩

theorem dist_nonneg (v u : I.Point) : 0 ≤ I.distSq v u :=
  rs_nonneg (fun _ _ => sq_nonneg _)

theorem zero_dist (F : I.Edges) : I.distSq (fun _ => 0) (I.integral F) ≤ (I.m:Rat) := by
  have h : rs (List.finRange I.m) (fun _ => 1) = (I.m:Rat) := by
    rw [rs_const,List.length_finRange,Rat.mul_one]
  rw [← h]
  apply rs_mono_fin
  intro e
  unfold integral
  cases F e <;> dsimp only <;> decide +kernel

theorem project_distance {b : Rat} (hb : 0 ≤ b) (z u : I.Point) (hu : I.inside b u) :
    I.distSq (I.project b z) u ≤ I.distSq z u := by
  let p := I.project b z
  let d := I.multiplier b z
  have hper : ∀ e,
      (p e-u e)*(p e-u e) ≤ (z e-u e)*(z e-u e) +
      2*d*(I.price e*u e-I.price e*p e) := by
    intro e
    have h : (p e-u e)*(p e-u e) ≤ (z e-u e)*(z e-u e) + 2*(d*I.price e)*(u e-p e) :=
      box_distance (z:=z e) (d:=d*I.price e) (hu.1 e).1 (hu.1 e).2
    grind
  have hsum := rs_mono_fin hper
  rw [rs_add,rs_smul,rs_sub] at hsum
  change I.distSq p u ≤ I.distSq z u + 2*d*(I.weight u - I.weight p) at hsum
  obtain ⟨h₁,_,h₂⟩ := I.multiplier_spec z hb
  have hnon : 2*d*(I.weight u-I.weight p) ≤ 0 := by
    rcases h₂ with h | h
    · change d = 0 at h
      rw [h]
      simp
      exact Rat.le_refl
    · change I.weight p = b at h
      have h0 : 0 ≤ d := h₁
      have h3 := hu.2
      have h4 := Rat.mul_le_mul_of_nonneg_left h3 h0
      rw [h]
      grind
  change I.distSq p u ≤ _
  grind

end ConstrainedForest.Instance
