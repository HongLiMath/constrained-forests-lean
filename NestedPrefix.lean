import PairPrefix
/-! Cardinality and nesting of all even and odd choices. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} {W : List (List α)} {i j : Nat} {f : List α → List α → α}
structure PrefixOrder (V : List α) (F : Nat → List α) : Prop where
  family : ∀ i, i ≤ V.length → Subfamily V (F i)
  length : ∀ i, i ≤ V.length → (F i).length = i
  nested : ∀ i j, i ≤ j → j ≤ V.length → InSet (F j) (F i)

structure PairsOf (W : List (List α)) (f : List α → List α → α) : Prop where
  unique : W.flatten.Nodup
  pairs : ∀ P ∈ W, P.length=2
  selected : ∀ P ∈ W, ∀ U, f U P ∈ P

namespace PairsOf
variable (h : PairsOf W f)
include h
theorem size : W.flatten.length = 2*W.length := flat_length_of h.pairs

theorem indexed (hi : i ≤ W.flatten.length) :
    (pairedTake f W i).Nodup ∧ (pairedTake f W i).length=i ∧
    InSet (pairedTake f W i) (W.take (i/2)).flatten ∧
    InSet (W.take ((i+1)/2)).flatten (pairedTake f W i) := by
  rw [h.size] at hi
  by_cases he : i%2=0
  · obtain ⟨k,hk⟩ : ∃ k, i=2*k := ⟨i/2,by omega⟩
    subst i
    rw [paired_even,show 2*k/2=k by omega,show (2*k+1)/2=k by omega]
    have hd := h.unique
    have he : W.flatten = (W.take k).flatten ++ (W.drop k).flatten := by
      rw [← List.flatten_append,List.take_append_drop]
    rw [he] at hd
    refine ⟨(List.nodup_append.mp hd).1,?_,fun _ ha => ha,fun _ ha => ha⟩
    rw [flat_length_of (k:=2) (fun _ hp => h.pairs _ (List.mem_of_mem_take hp)),
      List.length_take,Nat.min_eq_left (by omega)]
  · obtain ⟨k,hk⟩ : ∃ k, i=2*k+1 := ⟨i/2,by omega⟩
    subst i
    obtain ⟨L,P,R,rfl,hl⟩ := split_after (V:=W) (show k < W.length by omega)
    subst k
    rw [paired_odd,show (2*L.length+1)/2=L.length by omega,
      show (2*L.length+1+1)/2=L.length+1 by omega,take_left,List.take_length_add_append]
    have hm := h.selected P (by simp) L.flatten
    have hd := h.unique
    rw [List.flatten_append,List.flatten_cons,← List.append_assoc] at hd
    refine ⟨odd_nodup hd hm,?_,fun _ ha => List.mem_append.mpr (.inl ha),?_⟩
    · rw [List.length_append,flat_length_of (k:=2)
        (fun _ hp => h.pairs _ (List.mem_append.mpr (.inl hp)))]
      rfl
    · simp only [List.take_succ_cons,List.take_zero,List.flatten_append,List.flatten_cons,
        List.flatten_nil,List.append_nil]
      intro a ha
      rcases List.mem_append.mp ha with hu|hu
      · exact List.mem_append.mpr (.inl hu)
      · rw [List.mem_singleton.mp hu]; exact List.mem_append.mpr (.inr hm)

theorem order : PrefixOrder W.flatten (pairedTake f W) := by
  refine ⟨?_,fun _ hi => (h.indexed hi).2.1,?_⟩
  · intro i hi
    have hh := h.indexed hi
    exact ⟨hh.1,fun _ ha => flat_incl (fun _ hx => List.mem_of_mem_take hx) _
      (hh.2.2.2 _ ha)⟩
  · intro i j hij hj a ha
    by_cases he : i=j
    · rwa [← he]
    have hu := (h.indexed (Nat.le_trans hij hj)).2.2.2 a ha
    exact (h.indexed hj).2.2.1 a (flat_incl (take_incl W
      (show (i+1)/2 ≤ j/2 by omega)) a hu)
end PairsOf
end ConstrainedForest
