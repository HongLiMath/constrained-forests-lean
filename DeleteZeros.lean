import ProjectRoots
/-! All zero fundamental cuts may be dropped at once, including nested and disjoint successes. -/
set_option autoImplicit false
namespace ConstrainedForest.Restore
open BSet FG
variable {n : Nat} (V : List (Fin n)) (T S C : Graph (Fin n))
    {d : BSet (Fin n) → Bool} (hd : Proper d) (p v : Edge (Fin n) → Rat)

variable {V T S C hd p v} {q : Nat} {D : Graph (Fin n)}

variable (h : Tree V T) (g : LocalDemand V d)
include h g
theorem zero_closure (hi : InSet T D) (hz : ∀ i ∈ D, d (shore V T i)=false)
    {X : BSet (Fin n)} (hX : Stable (remaining T D) X) : d X=false := by
  obtain ⟨x,hx⟩ : ∃ x, x ∈ V := List.exists_mem_of_ne_nil V (by
    have := h.size;intro he;rw [he] at this;contradiction)
  rw [g.agree (rooted_same V x X)]
  apply atom_union_zero g.toProper (h.laminar_splits hx hi)
  · intro A ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact (g.agree (rooted_same V x (shore V T i))).symm.trans (hz i hi)
  · intro y z hn
    apply h.separating hx hn
    intro i hi he
    by_cases hm : i ∈ D
    · exact hm
    · exact False.elim (he (hX _ (List.mem_filter.mpr ⟨hi,by simp [hm]⟩)))

theorem zero_purchase (hv : ∀ i ∈ T, 0 ≤ v i)
    (hs : Subfamily T D) (hz : ∀ i ∈ D, d (shore V T i)=false) :
    InSet T (remaining T D) ∧ (∀ A, Stable (remaining T D) A → d A=false) ∧
      rs (remaining T D) v+rs D v ≤ rs T v :=
  ⟨fun _ hi => (List.mem_filter.mp hi).1,
    fun _ hX => zero_closure h g hs.incl hz hX,delete_split hs hv⟩

theorem delete_zeros (hv : ∀ i ∈ T, 0 ≤ v i) :
    let D := T.filter fun i => !(d (shore V T i))
    InSet T (remaining T D) ∧ (∀ A, Stable (remaining T D) A → d A=false) ∧
      rs (remaining T D) v+rs D v ≤ rs T v :=
  zero_purchase h g hv (Subfamily.filtered h.distinct _)
    (fun _ hi => by simpa using (List.mem_filter.mp hi).2)

#print axioms delete_zeros
end ConstrainedForest.Restore
