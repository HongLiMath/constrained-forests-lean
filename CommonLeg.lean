import RegionRounds
/-! A union bound on parity differences leaves a single leg traversing all the chosen splits. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open Planar BSet Kruskal Rect Strata
variable {n : Nat} (P : Mask n) (d : Table n) (T : Graph (Fin n)) (E : CircuitFinder)
    (x : Fin n) (t : Rat) (Z : Links n)

variable {P d T E x t Z} {X : Mask n} {α : Type} {R : List α}
    {Y : α → Mask n}

theorem shared_leg (hz : legal P Z)
    (hb : rs R (fun j => loadOn Z (mixCut X (Y j))) < loadOn Z X) :
    ∃ i ∈ Z, straddles X (legEnd i)=true ∧ ∀ j ∈ R, straddles (Y j) (legEnd i)=true := by
  apply Classical.byContradiction
  intro hn
  apply Rat.not_le.mpr hb
  simp only [leg_load,Circular.mass]
  rw [rs_swap]
  apply rs_mono
  intro i hi
  have hc : ∀ j ∈ R, 0 ≤ i.len*ind (straddles (mixCut X (Y j)) (legEnd i)) :=
    fun _ _ => Rat.mul_nonneg (hz i hi).2.2 (ind_nonneg _)
  cases he : straddles X (legEnd i) with
  | false =>
    rw [ind_false,Rat.mul_zero]
    exact rs_nonneg hc
  | true =>
    have hm : ∃ j ∈ R, straddles (Y j) (legEnd i)=false := by
      apply Classical.byContradiction
      intro hh
      apply hn
      refine ⟨_,hi,he,fun j hj => ?_⟩
      cases ha : straddles (Y j) (legEnd i)
      · exact False.elim (hh ⟨j,hj,ha⟩)
      · rfl
    obtain ⟨j,hj,hf⟩ := hm
    have hs := rs_ge hc hj
    rw [straddles_mix,he,hf] at hs
    exact hs
#print axioms shared_leg
end ConstrainedForest.FG
