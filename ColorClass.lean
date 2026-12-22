import ThreeColors
/-! A reproducible independent set containing at least one third
of the vertices. -/
set_option autoImplicit false
namespace ConstrainedForest.Pointing
variable {α : Type} (f : α → α) (V : List α)
def longer (A B : List α) := if B.length ≤ A.length then A else B
def largest (V : List α) (c : α → Nat) :=
  longer (longer (shade V c 0) (shade V c 1)) (shade V c 2)
def Independent (s : List α) := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a ≠ b

theorem prefer (A B : List α) :
    A.length ≤ (longer A B).length ∧ B.length ≤ (longer A B).length := by
  unfold longer; split <;> omega
theorem largest_shade (V : List α) (c : α → Nat) : ∃ i, largest V c = shade V c i := by
  unfold largest longer
  split <;> split <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩

variable {f V} {c : α → Nat}
theorem ProperColor.third_size (h : ProperColor f V c) :
    V.length ≤ 3*(largest V c).length := by
  have ht := total_shades h
  have h1 := prefer (shade V c 0) (shade V c 1)
  have h2 := prefer (longer (shade V c 0) (shade V c 1)) (shade V c 2)
  unfold largest; omega

theorem ProperColor.independent (h : ProperColor f V c) : Independent f (largest V c) := by
  obtain ⟨i,hi⟩ := largest_shade V c
  rw [hi]
  intro a ha b hb he hh
  obtain ⟨ha',hu⟩ := List.mem_filter.mp ha
  obtain ⟨hb',hv⟩ := List.mem_filter.mp hb
  exact h.diff a ha' b hb' he hh
    ((of_decide_eq_true hu).trans (of_decide_eq_true hv).symm)

variable [DecidableEq α]
def thirdSet (f : α → α) (V : List α) := largest V (paint f V.length V)
theorem thirdSet_spec (f : α → α) (hd : V.Nodup) :
    Subfamily V (thirdSet f V) ∧ Independent f (thirdSet f V) ∧
    V.length ≤ 3*(thirdSet f V).length := by
  have h := paint_spec f hd (Nat.le_refl V.length)
  refine ⟨?_,h.independent,h.third_size⟩
  unfold thirdSet
  obtain ⟨i,he⟩ := largest_shade V (paint f V.length V)
  rw [he]
  exact Subfamily.filtered hd _
end ConstrainedForest.Pointing
