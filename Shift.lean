import Dyadic
/-! Exact finite averaging of a randomly shifted floor.
There is a single breakpoint per price. -/
set_option autoImplicit false
namespace ConstrainedForest.Rounding
def pivot (x : Rat) := (x.floor:Rat)+1-x
theorem floor_interval (x : Rat) : (x.floor:Rat) ≤ x ∧ x < (x.floor:Rat)+1 := by
  have hh := Rat.lt_floor_add_one x
  rw [Rat.intCast_add,Rat.intCast_one] at hh
  exact ⟨Rat.floor_le _,hh⟩

theorem floor_eq {x : Rat} {k : Int} (h1 : (k:Rat) ≤ x) (h2 : x < (k:Rat)+1) :
    x.floor = k := by
  have he : ¬k+1 ≤ x.floor := by
    rw [Rat.le_floor_iff,Rat.intCast_add,Rat.intCast_one]
    exact Rat.not_le.mpr h2
  have := Rat.le_floor_iff.mpr h1
  omega

theorem floor_mono {x y : Rat} (h : x ≤ y) : x.floor ≤ y.floor :=
  Rat.le_floor_iff.mpr (Rat.le_trans (Rat.floor_le _) h)

theorem pivot_bounds (x : Rat) : 0 < pivot x ∧ pivot x ≤ 1 := by
  obtain ⟨h1,h2⟩ := floor_interval x
  unfold pivot
  grind

theorem shifted_floor (x : Rat) {v : Rat} (h0 : 0 ≤ v) (h1 : v < 1) :
    ((x+v).floor:Rat) = (x.floor:Rat)+1 - below (pivot x) v := by
  obtain ⟨hl,hr⟩ := floor_interval x
  by_cases hv : v < pivot x
  · rw [below,decide_eq_true hv,ind_true]
    unfold pivot at hv
    rw [floor_eq (k:=x.floor) (by grind) (by grind)]
    grind
  · rw [below,decide_eq_false hv,ind_false]
    unfold pivot at hv
    have he : (x+v).floor = x.floor+1 := by
      apply floor_eq <;> rw [Rat.intCast_add,Rat.intCast_one] <;> grind
    rw [he,Rat.intCast_add,Rat.intCast_one]
    grind

theorem unit_length {ds : Mesh} {xs : List Rat} (h : Part 0 1 xs ds) : extent ds = 1 := by
  rw [h.length]
  decide +kernel
theorem floor_mean {ds : Mesh} {xs : List Rat} (h : Part 0 1 xs ds) {x : Rat}
    (hx : pivot x ∈ xs) : area ds (fun v => ((x+v).floor:Rat)) = x := by
  have he : area ds (fun v => ((x+v).floor:Rat)) =
      area ds (fun v => (x.floor:Rat)+1 - below (pivot x) v) := by
    apply area_congr
    intro d hd
    have hh := h.valid d hd
    exact shifted_floor _ (Rat.le_of_lt hh.2.1) hh.2.2
  obtain ⟨h1,h2⟩ := pivot_bounds x
  rw [he,area_sub,area_const,unit_length h,Rat.one_mul,h.below_eq _ hx (Rat.le_of_lt h1) h2]
  unfold pivot
  grind

def pick (xs : List Rat) (f : Rat → Rat) :=
  ((argmin (fun d : Slice => f d.x) (mesh 0 1 xs)).getD ⟨0,0⟩).x

theorem pick_spec (xs : List Rat) (f : Rat → Rat) :
    let v := pick xs f
    (0 < v ∧ v < 1) ∧ f v ≤ area (mesh 0 1 xs) f := by
  let ds := mesh 0 1 xs
  have h : Part 0 1 xs ds := mesh_spec (by decide +kernel) _
  have hn : ∃ d, d ∈ ds := by
    cases he : ds with
    | nil =>
      have ht := unit_length h
      rw [he,extent,rs_nil] at ht
      exact False.elim ((by decide +kernel : (0:Rat) ≠ 1) ht)
    | cons d _ => exact ⟨d,List.mem_cons_self⟩
  obtain ⟨d,hd⟩ := argmin_exists (w:=fun r => f r.x) hn
  have hev : pick xs f = d.x := by unfold pick; change ((argmin _ ds).getD _).x = _; rw [hd]; rfl
  dsimp only
  rw [hev]
  obtain ⟨hm,hb⟩ := argmin_spec hd
  refine ⟨(h.valid _ hm).2,?_⟩
  have he := h.mono (f:=fun _ => f d.x) (g:=f) hb
  rw [area_const,unit_length h,Rat.one_mul] at he
  exact he
end ConstrainedForest.Rounding
