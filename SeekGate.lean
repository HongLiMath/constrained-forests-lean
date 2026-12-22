import SpanDegree
/-! The first admissible interface in a window of ten children. -/
set_option autoImplicit false
namespace ConstrainedForest
def seekGate (p : Nat → Bool) (i : Nat) : Option Nat :=
  ((List.range 10).map fun t => i+t).find? p

variable {p : Nat → Bool} {n i j : Nat}
theorem seek_yes (he : seekGate p i = some j) :
    i ≤ j ∧ j < i+10 ∧ p j = true := by
  unfold seekGate at he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
  have := List.mem_range.mp hk
  exact ⟨by omega, by omega, List.find?_some he⟩

theorem DenseGaps.seek (h : DenseGaps n p) (hi : 2 ≤ i) (hl : i+11 ≤ n) :
    ∃ j, seekGate p i = some j := by
  obtain ⟨j,hle,hlt,hp⟩ := h.dense _ hi hl
  cases he : seekGate p i with
  | some x => exact ⟨x,rfl⟩
  | none =>
    have hx : j ∈ (List.range 10).map (fun t => i+t) :=
      List.mem_map.mpr ⟨j-i,List.mem_range.mpr (by omega),by omega⟩
    have hs := List.find?_eq_none.mp he j hx
    simp [hp] at hs

theorem DenseGaps.middle (h : DenseGaps n p) (hi : p i = true) (hj : p j = true)
    (hl : i+10 < j) : ∃ t, seekGate p (i+1) = some t ∧ i < t ∧ t ≤ i+10 ∧ t < j ∧ p t = true := by
  have := h.range _ hi
  have := h.range _ hj
  obtain ⟨t,ht⟩ := h.seek (i:=i+1) (by omega) (by omega)
  obtain ⟨ha,hb,hc⟩ := seek_yes ht
  exact ⟨t,ht,by omega,by omega,by omega,hc⟩
end ConstrainedForest
