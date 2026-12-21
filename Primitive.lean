import DensityCap
/-! A finite integral of the density. The implementation uses one
clipped interval per price and needs no real analysis oracle. -/
set_option autoImplicit false
namespace ConstrainedForest

theorem clip_rectangle {x y a b : Rat} (h : x ≤ y) (k : a ≤ b) :
    clipped x y b - clipped x y a = clipped a b y - clipped a b x := by
  let f := fun u v : Rat => if v ≤ u then (0:Rat) else v-u
  have e : ∀ u v t : Rat, u ≤ v → clipped u v t = f u t - f v t := by
    intro u v t huv
    unfold clipped f
    by_cases ht : t ≤ u
    · rw [if_pos ht,if_pos ht,if_pos (Rat.le_trans ht huv)]; decide +kernel
    rw [if_neg ht,if_neg ht]
    by_cases he : t ≤ v
    · rw [if_pos he]
      split
      next he' =>
        rw [Rat.le_antisymm he he']
        grind
      grind
    rw [if_neg he,if_pos (Rat.le_of_lt (Rat.not_le.mp he))]
    grind
  have t : ∀ u v, f u v = f v u + (v-u) := by
    intro u v
    unfold f
    by_cases he : v ≤ u
    · rw [if_pos he]
      split
      next hu => rw [Rat.le_antisymm he hu]; grind
      grind
    rw [if_neg he,if_pos (Rat.le_of_lt (Rat.not_le.mp he)),Rat.zero_add]
  rw [e x y b h,e x y a h,e a b y k,e a b x k,t x b,t y b,t x a,t y a]
  grind

namespace Rounding
def primitive (xs : List Rat) (t : Rat) :=
  t + 32 * rs xs (fun p => clipped (p/16) (p/8) t)
def radii (xs : List Rat) := xs.map (fun p => p/16) ++ xs.map (fun p => p/8)

variable {x y p : Rat} {q : Phase} {xs : List Rat}

theorem band_boolean (hp : 0 ≤ p) :
    (fun t => ind (activeBand t p)) = fun t => below (p/8) t - below (p/16) t := by
  have ha := (band_position hp).2.1
  funext t
  by_cases hl : t < p/16
  · have hu := lt_le hl ha
    simp [activeBand,below,hl,hu,Rat.not_le.mpr hl]
    <;> grind
  · by_cases hu : t < p/8 <;> simp [activeBand,below,hl,hu,Rat.not_lt.mp hl] <;> grind

namespace GridPrices
variable (h : GridPrices q xs)
include h
theorem integral {ds : Mesh} (hxy : x ≤ y) (hm : Part x y (radii xs) ds) :
    area ds (density xs) = primitive xs y - primitive xs x := by
  have he : ∀ p ∈ xs, area ds (fun t => ind (activeBand t p)) =
      clipped (p/16) (p/8) y - clipped (p/16) (p/8) x := by
    intro p hp
    have hn := Rat.le_of_lt (h.price _ hp).pos
    have hl : p/16 ∈ radii xs := List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have hr : p/8 ∈ radii xs := List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    rw [band_boolean hn,area_sub,hm.clipped_eq hr,hm.clipped_eq hl,
      clip_rectangle hxy (band_position hn).2.1]
  unfold density primitive
  rw [area_add,area_const,hm.length,Rat.mul_one,area_smul,area_rs,rs_congr he,rs_sub]
  grind

theorem zero : primitive xs 0 = 0 := by
  have he : ∀ p ∈ xs, clipped (p/16) (p/8) 0 = 0 := fun p hp =>
    clip_zero _ (band_position (Rat.le_of_lt (h.price p hp).pos)).1
  rw [primitive,rs_eq_zero he,Rat.mul_zero,Rat.add_zero]

theorem step (hxy : x ≤ y) : x + (primitive xs y - primitive xs x) ≥ y ∧
    primitive xs y - primitive xs x ≤ densityCap * (y-x) := by
  have hm := mesh_spec hxy (radii xs)
  have hb : ∀ t, 1 ≤ density xs t := by
    intro t
    have hn : 0 ≤ rs xs (fun p => ind (activeBand t p)) := rs_nonneg (fun _ _ => ind_nonneg _)
    unfold density
    grind
  have lo := hm.mono (f:=fun _ => 1) (fun d _ => hb d.x)
  have hi := hm.mono (g:=fun _ => densityCap) (fun d _ => h.density_bound d.x)
  rw [area_const,hm.length,Rat.mul_one,h.integral hxy hm] at lo
  rw [area_const,hm.length,Rat.mul_comm _ densityCap,h.integral hxy hm] at hi
  exact ⟨(show ∀ x y z : Rat, y-x ≤ z → y ≤ x+z by intros; grind) _ _ _ lo,hi⟩

theorem monotone (hxy : x ≤ y) : primitive xs x ≤ primitive xs y := by
  exact (show ∀ x y a b : Rat, x ≤ y → y ≤ x+(b-a) → a ≤ b by intros; grind)
    _ _ _ _ hxy (h.step hxy).1

theorem primitive_bound (hx : 0 ≤ x) : primitive xs x ≤ densityCap*x := by
  have hh := (h.step hx).2
  rw [h.zero,show ∀ a : Rat, a-0=a by intros; grind,show ∀ a : Rat, a-0=a by intros; grind] at hh
  exact hh
end GridPrices
end Rounding
end ConstrainedForest
