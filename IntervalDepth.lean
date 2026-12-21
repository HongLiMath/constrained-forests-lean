import Walk
/-! Distance cones on a physical edge. At its apex the preferred
endpoint may switch. These formulae remain valid for zero-cost copies. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
variable {n : Nat} {P K : BSet (Fin n)} {f g : Fin n → Rat} {L t s : Rat}
theorem Close.restrict (h : Close K f g L) (hk : BSet.sub P K) :
    Close P f g L := fun a ha => h a (hk a ha)

theorem along_left {a b : Rat} (h : a ≤ L+b) : along L 0 a b = a := by
  unfold along least; split <;> grind -ring
theorem along_right {a b : Rat} (h : b ≤ L+a) : along L L a b = b := by
  rw [along,show L-L = 0 by grind,Rat.zero_add]
  unfold least
  split
  next he => exact Rat.le_antisymm he h
  rfl

theorem least_move {a b x y u : Rat} (ha : a ≤ u+x) (hb : b ≤ u+y) :
    least a b ≤ u+least x y := by
  unfold least
  split <;> split <;> grind

theorem along_diff (a b : Rat) (he : s ≤ t) :
    along L s a b ≤ (t-s)+along L t a b ∧ along L t a b ≤ (t-s)+along L s a b := by
  have aux : ∀ u : Rat, u + s = t →
      along L s a b ≤ u+along L t a b ∧ along L t a b ≤ u+along L s a b := by
    intro u _
    constructor <;> apply least_move <;> grind
  exact aux _ (by grind)
theorem interval_diff (f g : Fin n → Rat) (L : Rat) (he : s ≤ t) :
    Close K (OnInterval f g L s) (OnInterval f g L t) (t-s) :=
  fun _ _ => along_diff _ _ he

theorem depth_along (hn : ∃ a, P a = true) (f g : Fin n → Rat) (L t : Rat) :
    depth P (OnInterval f g L t) = along L t (depth P f) (depth P g) := by
  obtain ⟨a,ha,hf,hs⟩ := nearest hn f
  obtain ⟨b,hb,hg,hu⟩ := nearest hn g
  obtain ⟨c,hc,he,hv⟩ := nearest hn (OnInterval f g L t)
  apply Rat.le_antisymm
  · apply least_bound
    · rw [hf]; exact Rat.le_trans (hv _ ha) (least_left _ _)
    · rw [hg]; exact Rat.le_trans (hv _ hb) (least_right _ _)
  · rw [he]
    exact least_bound
      (Rat.le_trans (least_left _ _) (Rat.add_le_add_left.mpr (hs _ hc)))
      (Rat.le_trans (least_right _ _) (Rat.add_le_add_left.mpr (hu _ hc)))

theorem depth_agree (hn : ∃ a, P a = true) (h : ∀ a, P a = true → f a = g a) :
    depth P f = depth P g := by
  have ht : Close P f g 0 := by
    intro a ha
    rw [h a ha,Rat.zero_add]
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  have h1 := ht.shift hn
  have h2 := ht.symm.shift hn
  rw [Rat.zero_add] at h1 h2
  exact Rat.le_antisymm h1 h2

theorem Close.interval_left (h : Close K f g L) :
    ∀ a, K a = true → OnInterval f g L 0 a = f a :=
  fun _ ha => along_left (h _ ha).1
theorem Close.interval_right (h : Close K f g L) :
    ∀ a, K a = true → OnInterval f g L L a = g a :=
  fun _ ha => along_right (h _ ha).2

def apex (L a b : Rat) := (L+b-a)/2
theorem apex_range {a b : Rat} (ha : a ≤ L+b) (hb : b ≤ L+a) :
    0 ≤ apex L a b ∧ apex L a b ≤ L := by
  have := twice_half (L+b-a); unfold apex; grind
theorem apex_before {a b : Rat} (h : t ≤ apex L a b) : along L t a b = t+a := by
  have := twice_half (L+b-a); unfold apex at h; unfold along least; split <;> grind -ring
theorem apex_after {a b : Rat} (h : apex L a b ≤ t) : along L t a b = L-t+b := by
  have := twice_half (L+b-a); unfold apex at h; unfold along least; split <;> grind -ring
end ConstrainedForest.Kruskal
