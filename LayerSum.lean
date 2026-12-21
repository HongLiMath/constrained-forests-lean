import Mesh
/-! Equality of distributions for finite lists of nonnegative prices. -/
set_option autoImplicit false
namespace ConstrainedForest

def tailCount (xs : List Rat) (t : Rat) := rs xs (fun p => ind (decide (t ≤ p)))

theorem Part.upper_area {m : Rat} {xs : List Rat} {ds : Mesh} (h : Part 0 m xs ds)
    {p : Rat} (hp : p ∈ xs) (h0 : 0 ≤ p) (hm : p ≤ m) :
    area ds (fun t => ind (decide (t ≤ p))) = p := by
  have he : area ds (fun t => ind (decide (t ≤ p))) = area ds (below p) := by
    apply area_congr
    intro d hd
    have hn : d.x ≠ p := by intro e; exact h.avoids d hd (e.symm ▸ hp)
    unfold below
    have hh : d.x ≤ p ↔ d.x < p :=
      ⟨fun he => Rat.not_le.mp (fun h' => hn (Rat.le_antisymm he h')),Rat.le_of_lt⟩
    simp [hh]
  rw [he,h.below_eq _ hp h0 hm]
  grind

theorem Part.count_area {m : Rat} {xs : List Rat} {ds : Mesh} (h : Part 0 m xs ds)
    {ys : List Rat} (hy : ∀ p ∈ ys, p ∈ xs ∧ 0 ≤ p ∧ p ≤ m) :
    area ds (tailCount ys) = rs ys id := by
  unfold tailCount
  rw [area_rs ds ys (fun t p => ind (decide (t ≤ p)))]
  apply rs_congr
  intro p hp
  obtain ⟨h1,h2,h3⟩ := hy p hp
  exact h.upper_area h1 h2 h3

theorem equal_distribution {xs ys : List Rat} (hx : ∀ p ∈ xs, 0 ≤ p) (hy : ∀ p ∈ ys, 0 ≤ p)
    (h : ∀ t, 0 < t → tailCount xs t = tailCount ys t) : rs xs id = rs ys id := by
  let m := rs (xs++ys) id
  have hn : ∀ p ∈ xs++ys, 0 ≤ id p := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hx _ hp
    · exact hy _ hp
  have hd := mesh_spec (show 0 ≤ m from rs_nonneg hn) (xs++ys)
  have hf : ∀ p ∈ xs++ys, p ∈ xs++ys ∧ 0 ≤ p ∧ p ≤ m :=
    fun _ hp => ⟨hp,hn _ hp,rs_ge hn hp⟩
  rw [← hd.count_area (ys:=xs) (fun p hp => hf p (List.mem_append.mpr (.inl hp))),
    ← hd.count_area (ys:=ys) (fun p hp => hf p (List.mem_append.mpr (.inr hp)))]
  exact area_congr (fun d hmem => h _ (hd.valid d hmem).2.1)
end ConstrainedForest
