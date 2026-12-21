import Metric
/-! Exact finite integration of step functions, with sampling points
strictly inside the open intervals between breakpoints. -/
set_option autoImplicit false
namespace ConstrainedForest

structure Slice where
  x : Rat
  width : Rat

abbrev Mesh := List Slice
def area (ds : Mesh) (f : Rat → Rat) := rs ds (fun d => d.width * f d.x)
def extent (ds : Mesh) := rs ds Slice.width
def below (x : Rat) (u : Rat) := ind (decide (u < x))

theorem area_const (ds : Mesh) (c : Rat) : area ds (fun _ => c) = extent ds * c :=
  rs_mul _ _ _
theorem area_add (ds : Mesh) (f g : Rat → Rat) :
    area ds (fun x => f x + g x) = area ds f + area ds g := by
  simp only [area,Rat.mul_add,rs_add]
theorem area_sub (ds : Mesh) (f g : Rat → Rat) :
    area ds (fun x => f x - g x) = area ds f - area ds g := by
  unfold area
  rw [← rs_sub]
  apply rs_congr
  intro x _
  grind
theorem area_mul (ds : Mesh) (f : Rat → Rat) (c : Rat) :
    area ds (fun x => f x * c) = area ds f * c := by
  simp only [area,← Rat.mul_assoc,rs_mul]
theorem area_smul (ds : Mesh) (c : Rat) (f : Rat → Rat) :
    area ds (fun x => c*f x) = c*area ds f := by
  unfold area
  rw [← rs_smul]
  apply rs_congr
  intro x _
  grind
theorem area_rs {α : Type} (ds : Mesh) (xs : List α) (f : Rat → α → Rat) :
    area ds (fun x => rs xs (f x)) = rs xs (fun i => area ds (fun x => f x i)) := by
  unfold area
  rw [rs_swap xs ds]
  exact rs_congr (fun _ _ => (rs_smul _ _ _).symm)
theorem area_congr {ds : Mesh} {f g : Rat → Rat} (h : ∀ d ∈ ds, f d.x = g d.x) :
    area ds f = area ds g :=
  rs_congr (fun d hd => congrArg (fun z => d.width*z) (h d hd))

structure Part (a b : Rat) (xs : List Rat) (ds : Mesh) : Prop where
  valid : ∀ d ∈ ds, 0 < d.width ∧ a < d.x ∧ d.x < b
  avoids : ∀ d ∈ ds, d.x ∉ xs
  length : extent ds = b-a
  below_eq : ∀ x ∈ xs, a ≤ x → x ≤ b → area ds (below x) = x-a

namespace Part
variable {a b : Rat} {xs : List Rat} {ds : Mesh}
  (h : Part a b xs ds)
include h
theorem mono {f g : Rat → Rat} (he : ∀ d ∈ ds, f d.x ≤ g d.x) :
    area ds f ≤ area ds g :=
  rs_mono (fun d hd => Rat.mul_le_mul_of_nonneg_left (he d hd) (Rat.le_of_lt (h.valid d hd).1))
theorem nonneg {f : Rat → Rat} (he : ∀ d ∈ ds, 0 ≤ f d.x) :
    0 ≤ area ds f :=
  rs_nonneg (fun d hd => Rat.mul_nonneg (Rat.le_of_lt (h.valid d hd).1) (he d hd))
theorem zero {x : Rat} (hx : x ≤ a) : area ds (below x) = 0 := by
  apply rs_eq_zero
  intro d hd
  have hx' : ¬d.x < x := by have := h.valid d hd; grind
  simp [below,hx']
theorem full {x : Rat} (hx : b ≤ x) : area ds (below x) = b-a := by
  have hh : area ds (below x) = area ds (fun _ => 1) := by
    apply area_congr
    intro d hd
    have hx' : d.x < x := by have := h.valid d hd; grind
    simp [below,hx']
  rw [hh,area_const,h.length,Rat.mul_one]
theorem enlarge {x : Rat} (hx : x ≤ a ∨ b ≤ x) : Part a b (x::xs) ds := by
  refine ⟨h.valid,?_,h.length,?_⟩
  · intro d hd
    have := h.valid d hd
    have := h.avoids d hd
    simp only [List.mem_cons]
    grind
  · intro u hu h1 h2
    rcases List.mem_cons.mp hu with rfl | hu
    · rcases hx with hx | hx
      · rw [h.zero hx,Rat.le_antisymm hx h1,Rat.sub_eq_add_neg,Rat.add_neg_cancel]
      · rw [h.full hx,Rat.le_antisymm hx h2]
    · exact h.below_eq _ hu h1 h2
end Part

theorem part_join {a b c : Rat} {xs : List Rat} {ds es : Mesh}
    (hab : a < b) (hbc : b < c) (h : Part a b xs ds) (g : Part b c xs es) :
    Part a c (b::xs) (ds++es) := by
  have l := h.enlarge (x:=b) (.inr Rat.le_refl)
  have r := g.enlarge (x:=b) (.inl Rat.le_refl)
  constructor
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · have := h.valid d hd; grind
    · have := g.valid d hd; grind
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact l.avoids _ hd
    · exact r.avoids _ hd
  · change rs (ds++es) Slice.width = _
    rw [rs_append]
    change extent ds + extent es = _
    rw [h.length,g.length]
    grind
  · intro x hx ha hc
    unfold area
    rw [rs_append]
    change area ds (below x) + area es (below x) = _
    by_cases hb : x ≤ b
    · rw [l.below_eq _ hx ha hb,g.zero hb,Rat.add_zero]
    · have hb' : b ≤ x := by grind
      rw [h.full hb',r.below_eq x hx hb' hc]
      grind

def mesh (a b : Rat) : List Rat → Mesh
  | [] => if a < b then [⟨(a+b)/2,b-a⟩] else []
  | x::xs => if a < x ∧ x < b then mesh a x xs ++ mesh x b xs else mesh a b xs

theorem mesh_spec {a b : Rat} (hab : a ≤ b) (xs : List Rat) :
    Part a b xs (mesh a b xs) := by
  induction xs generalizing a b with
  | nil =>
    rw [mesh]
    split
    next h =>
      constructor
      · intro d hd
        simp only [List.mem_singleton] at hd
        subst d
        have hh : 2*((a+b)/2) = a+b := by
          rw [Rat.mul_comm,Rat.div_mul_cancel (by decide)]
        dsimp
        grind
      · simp
      · simp [extent]
      · simp
    next h =>
      constructor
      · simp
      · simp
      · change 0 = b-a
        rw [Rat.le_antisymm hab (show b ≤ a by grind),Rat.sub_eq_add_neg,Rat.add_neg_cancel]
      · simp
  | cons x xs ih =>
    rw [mesh]
    split
    next h => exact part_join h.1 h.2 (ih (Rat.le_of_lt h.1)) (ih (Rat.le_of_lt h.2))
    next h => exact (ih hab).enlarge (by grind)
end ConstrainedForest
