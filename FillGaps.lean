import GateBracket
/-! The uncovered children remain individual children at the top. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} [DecidableEq α] {V : List α} {Z : List (List α)}
def withSingles (V : List α) (Z : List (List α)) :=
  (leftover V Z).map (fun a => [a]) ++ Z

theorem Pieces.singles (h : Pieces V Z) (hd : V.Nodup) : Grouping V (withSingles V Z) := by
  have ht : Subfamily V (leftover V Z) := Subfamily.filtered hd _
  have hs : Pieces V ((leftover V Z).map fun a => [a]) := by
    refine Pieces.image ht.unique ?_ (fun a _ => ⟨a,by simp⟩) ?_
    · intro a ha
      exact ⟨by simp,fun x hx => (List.mem_singleton.mp hx).symm ▸ ht.incl _ ha⟩
    · intro i _ j _ x hx hy
      exact (List.mem_singleton.mp hx).symm.trans (List.mem_singleton.mp hy)
  have hr : Pieces V (withSingles V Z) := by
    apply hs.combine h
    intro a ha
    obtain ⟨A,hA,hx⟩ := List.mem_flatten.mp ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hA
    have he := List.mem_singleton.mp hx
    subst b
    exact (mem_leftover.mp hb).2
  refine ⟨hr.unique,hr.nonempty,hr.within,?_,hr.separate⟩
  intro a ha
  by_cases he : a ∈ Z.flatten
  · obtain ⟨A,hA,hx⟩ := List.mem_flatten.mp he
    exact ⟨A,List.mem_append.mpr (.inr hA),hx⟩
  · exact ⟨[a],List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨a,mem_leftover.mpr ⟨ha,he⟩,rfl⟩)),by simp⟩

theorem Pieces.still_many (h : Pieces V Z) (hd : V.Nodup) (hm : 2 ≤ V.length)
    {a : α} (ha : a ∈ leftover V Z) : 2 ≤ (withSingles V Z).length := by
  have hh := left_accounted hd h
  have hp := List.length_pos_of_mem ha
  rw [withSingles,List.length_append,List.length_map]
  by_cases he : Z = []
  · rw [he,List.flatten_nil,List.length_nil] at hh
    rw [he,List.length_nil]
    omega
  · obtain ⟨A,hA⟩ := List.exists_mem_of_ne_nil Z he
    have := List.length_pos_of_mem hA
    omega
end ConstrainedForest
