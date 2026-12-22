import GateDensity
/-! Half-open intervals of nested finite prefixes. The list order is
irrelevant and all cardinalities and containment tests are exact. -/
set_option autoImplicit false
namespace ConstrainedForest
open FG
variable {α : Type} [DecidableEq α] {V U : List α} {a : α} {i j k : Nat}

theorem remove_length (hd : V.Nodup) (hu : Subfamily V U) :
    (removePath V U).length+U.length=V.length := by
  have hr := remove_sub hd U
  have ht : Subfamily V (removePath V U ++ U) := by
    refine ⟨List.nodup_append.mpr ⟨hr.unique,hu.unique,?_⟩,?_⟩
    · intro x hx y hy he
      exact (mem_removePath.mp hx).2 (he.symm ▸ hy)
    · intro x hx
      exact (List.mem_append.mp hx).elim (hr.incl _) (hu.incl _)
  have hs : InSet (removePath V U++U) V := by
    intro x hx
    by_cases hh : x ∈ U
    · exact List.mem_append.mpr (.inr hh)
    · exact List.mem_append.mpr (.inl (mem_removePath.mpr ⟨hx,hh⟩))
  rw [← List.length_append]
  exact Nat.le_antisymm ht.size (length_included hd hs)

def cutSpan (F : Nat → List α) (i j : Nat) := removePath (F j) (F i)

variable {F : Nat → List α}
@[simp] theorem in_portion : a ∈ cutSpan F i j ↔ a ∈ F j ∧ a ∉ F i := mem_removePath

namespace PrefixOrder
variable (h : PrefixOrder V F)
include h
theorem portion_sub (i : Nat) (hj : j ≤ V.length) : Subfamily V (cutSpan F i j) :=
  (h.family j hj).trans (remove_sub (h.family j hj).unique _)
theorem portion_size (hi : i ≤ j) (hj : j ≤ V.length) :
    (cutSpan F i j).length+i = j := by
  have hs : Subfamily (F j) (F i) :=
    ⟨(h.family _ (Nat.le_trans hi hj)).unique,h.nested _ _ hi hj⟩
  have he := remove_length (h.family _ hj).unique hs
  rw [h.length i (Nat.le_trans hi hj),h.length j hj] at he
  exact he

theorem portion_split (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ V.length) :
    InSet (cutSpan F i k) (cutSpan F i j ++ cutSpan F j k) ∧
    InSet (cutSpan F i j ++ cutSpan F j k) (cutSpan F i k) ∧
    ∀ x ∈ cutSpan F i j, x ∉ cutSpan F j k := by
  refine ⟨?_,?_,fun _ hx hy => (in_portion.mp hy).2 (in_portion.mp hx).1⟩
  · intro x hx
    apply in_portion.mpr
    rcases List.mem_append.mp hx with he|he
    · obtain ⟨hu,hv⟩ := in_portion.mp he
      exact ⟨h.nested _ _ hj hk _ hu,hv⟩
    · obtain ⟨hu,hv⟩ := in_portion.mp he
      exact ⟨hu,fun hz => hv (h.nested _ _ hi (Nat.le_trans hj hk) _ hz)⟩
  · intro x hx
    obtain ⟨hu,hv⟩ := in_portion.mp hx
    by_cases he : x ∈ F j
    · exact List.mem_append.mpr (.inl (in_portion.mpr ⟨he,hv⟩))
    · exact List.mem_append.mpr (.inr (in_portion.mpr ⟨hu,he⟩))

theorem portion_live (hi : i < j) (hj : j ≤ V.length) :
    ∃ a, a ∈ cutSpan F i j := by
  have ht := h.portion_size (Nat.le_of_lt hi) hj
  exact List.exists_mem_of_ne_nil _ (by intro he; rw [he,List.length_nil] at ht; omega)
end PrefixOrder
end ConstrainedForest
