import ThirdCapacity
/-! Keep only the paid part of the forest returned by the auxiliary GW run. -/
set_option autoImplicit false
namespace ConstrainedForest.Restore
open BSet FG
variable {α : Type} {n : Nat} {d : BSet (Fin n) → Bool} (h : Proper d)


variable {D G : Graph (Fin n)} {p : Edge (Fin n) → Rat}

theorem recovered (hp : ∀ i ∈ D, 0 ≤ p i)
    (hf : ∀ X, d X=true → Stable G X → 3 ≤ width D X) :
    let L := recover h D G p
    InSet D L ∧ (∀ X, Stable G X → Stable L X → d X=false) ∧
      3*rs L p ≤ 2*rs D p := by
  have hn : ∀ a ∈ pool D G, 0 ≤ level a := by
    intro a _
    unfold level;split <;> decide +kernel
  obtain ⟨h1,h2,h3⟩ := listed h (bills hp G) hn (e:=Prod.snd) (fun X hx => third (hf _ hx))
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨ha,hb⟩ := List.mem_filter.mp ha
    rcases tag_mem.mp (h1 _ ha) with hh|hh
    · exact hh.2
    · simp [hb] at hh
  · intro X hg hl
    apply h2
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    rcases tag_mem.mp (h1 _ ha) with ⟨ht,_⟩|⟨_,ht⟩
    · exact hl _ (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,ht⟩,rfl⟩)
    · exact hg _ ht
  · rw [recover,paid_sum]
    rw [budget] at h3
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h3 (show (0:Rat)≤3 by decide))
      (by rw [← Rat.mul_assoc,← Rat.mul_assoc,show (3:Rat)*2*(1/3)=2 by decide +kernel]
          exact Rat.le_refl)

#print axioms recovered
end ConstrainedForest.Restore
