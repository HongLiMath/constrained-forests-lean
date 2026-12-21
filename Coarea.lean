import Mesh
/-! Layer-cake formulas for weighted internal edges and external ports. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

def gap (x y : Rat) := if x ≤ y then y-x else x-y
theorem gap_comm (x y : Rat) : gap x y = gap y x := by
  unfold gap
  split
  next hl =>
    split
    next hr => rw [Rat.le_antisymm hl hr]
    next => rfl
  next hl => rw [if_pos (show y ≤ x by grind)]
theorem gap_nonneg (x y : Rat) : 0 ≤ gap x y := by unfold gap; split <;> grind
theorem gap_le {x y z : Rat} : gap x y ≤ z ↔ x-y ≤ z ∧ y-x ≤ z := by
  unfold gap; split <;> grind
theorem gap_diag (x : Rat) : gap x x = 0 := by
  rw [gap,if_pos Rat.le_refl,Rat.sub_eq_add_neg,Rat.add_neg_cancel]

theorem Part.measure {a b : Rat} {xs : List Rat} {ds : Mesh}
    (h : Part a b xs ds) {x y : Rat} (hx : x ∈ xs) (hy : y ∈ xs)
    (h0 : a ≤ x) (h1 : x ≤ b) (h2 : a ≤ y) (h3 : y ≤ b) :
    area ds (fun s => ind (decide (s < x) != decide (s < y))) = gap x y := by
  have ex := h.below_eq x hx h0 h1
  have ey := h.below_eq y hy h2 h3
  unfold gap
  split
  next he =>
    have ha : (fun s => ind (decide (s < x) != decide (s < y))) =
        fun s => below y s - below x s := by
      funext s
      by_cases sx : s < x <;> by_cases sy : s < y <;> simp [below,sx,sy] <;> grind
    rw [ha,area_sub,ex,ey]
    grind
  next he =>
    have ha : (fun s => ind (decide (s < x) != decide (s < y))) =
        fun s => below x s - below y s := by
      funext s
      by_cases sx : s < x <;> by_cases sy : s < y <;> simp [below,sx,sy] <;> grind
    rw [ha,area_sub,ex,ey]
    grind

variable {n : Nat}
def values (f : Fin n → Rat) := (List.finRange n).map f
theorem mem_values (f : Fin n → Rat) (v : Fin n) : f v ∈ values f :=
  List.mem_map.mpr ⟨v,mem_all v,rfl⟩
def above (f : Fin n → Rat) (s : Rat) : BSet (Fin n) := fun v => decide (s < f v)

namespace Instance
variable (I : Instance)
abbrev Coord := I.Vertex → Rat

def insideSum (U : I.Cut) (y c : I.Point) :=
  rs (List.finRange I.m) (fun e => if I.inner U e then y e*c e else 0)
def outsideSum (U : I.Cut) (y : I.Point) (g : I.Coord) :=
  I.boundary U y (fun e => g (I.port U e))
def variation (g : I.Coord) (e : Fin I.m) := gap (g (I.left e)) (g (I.right e))

theorem inside_actual (U : I.Cut) (y : I.Point) :
    I.insideSum U y I.price = I.internalCost U y := by
  apply rs_congr
  intro e _
  rw [Rat.mul_comm]
theorem inside_mono {U : I.Cut} {y f g : I.Point} (hy : ∀ e, 0 ≤ y e)
    (h : ∀ e, I.internalEdges U y e = true → f e ≤ g e) :
    I.insideSum U y f ≤ I.insideSum U y g := by
  apply rs_mono_fin
  intro e
  cases he : I.inner U e with
  | false => simp; exact Rat.le_refl
  | true =>
    simp only [if_true]
    by_cases hp : 0 < y e
    · exact Rat.mul_le_mul_of_nonneg_left (h e (by simp [internalEdges,cap,support,he,hp])) (hy e)
    · have hz : y e = 0 := Rat.le_antisymm (by grind) (hy e)
      rw [hz,Rat.zero_mul,Rat.zero_mul]
      exact Rat.le_refl

theorem coarea_p {xs : List Rat} {ds : Mesh} {b : Rat}
    (h : Part 0 b xs ds) (U : I.Cut) (y : I.Point) (f : I.Coord)
    (hf : ∀ v, f v ∈ xs ∧ 0 ≤ f v ∧ f v ≤ b) :
    area ds (fun s => I.pCut U y (above f s)) = I.insideSum U y (I.variation f) := by
  unfold pCut insideSum
  rw [area_rs]
  apply rs_congr
  intro e _
  cases he : I.inner U e with
  | false =>
    simp only [Bool.false_eq_true,if_false,area_const,Rat.mul_zero]
  | true =>
    simp only [if_true,area_smul]
    obtain ⟨hl,h1,h2⟩ := hf (I.left e)
    obtain ⟨hr,h3,h4⟩ := hf (I.right e)
    exact congrArg (fun z => y e*z) (h.measure hl hr h1 h2 h3 h4)

theorem coarea_a {xs : List Rat} {ds : Mesh} {b : Rat}
    (h : Part 0 b xs ds) (U : I.Cut) (y : I.Point) (f : I.Coord)
    (hf : ∀ v, f v ∈ xs ∧ 0 ≤ f v ∧ f v ≤ b) :
    area ds (fun s => I.aCut U y (above f s)) = I.outsideSum U y f := by
  unfold aCut outsideSum boundary
  rw [area_rs]
  apply rs_congr
  intro e _
  rw [area_mul]
  unfold chargeOn
  cases he : I.cutBit U e with
  | false => simp [area_const]
  | true =>
    obtain ⟨hl,h1,h2⟩ := hf (I.port U e)
    simp only [if_true]
    change area ds (below (f (I.port U e))) * y e = _
    rw [h.below_eq _ hl h1 h2]
    grind

theorem outside_control {y c : I.Point} {U : I.Cut} {t : Rat}
    (hy : ∀ e, 0 ≤ y e) (h : I.MinimumRegion y t U) (f : I.Coord)
    (hf : ∀ v, 0 ≤ f v) {a : I.Vertex} (ha : I.terminalsIn U a = true)
    (hz : f a = 0) (hd : ∀ e, I.internalEdges U y e = true → I.variation f e ≤ c e) :
    I.outsideSum U y f ≤ I.insideSum U y c := by
  let xs := values f
  have part := mesh_spec (top_spec xs).1 xs
  have hv := fun v => And.intro (mem_values f v)
    (And.intro (hf v) ((top_spec xs).2 (f v) (mem_values f v)))
  apply Rat.le_trans _ (I.inside_mono hy hd)
  rw [← I.coarea_a part _ _ _ hv,← I.coarea_p part _ _ _ hv]
  apply part.mono
  intro d hd
  apply I.p_dominates h ha
  have := (part.valid d hd).2.1
  simp [above,hz]
  grind

end Instance
end ConstrainedForest
