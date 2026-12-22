import LevelBound
/-! At some common index, two nondecreasing counts below K must both stay fixed. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

variable {z b : Rat} {K : Nat}

variable {a : Nat → Rat} {j : Nat} {r : Branch n}

theorem simultaneous (f g : Nat → Nat) (hf : ∀ j, f j ≤ f (j+1)) (hg : ∀ j, g j ≤ g (j+1))
    (hb : f (2*K) < K) (hc : g (2*K) < K) :
    ∃ j, j < 2*K ∧ f (j+1)=f j ∧ g (j+1)=g j := by
  apply Classical.byContradiction
  intro hn
  have hx : ∀ i, i ≤ 2*K → i ≤ f i + g i := by
    intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have h1 := hf i
      have h2 := hg i
      have h3 := ih (by omega)
      have h4 : ¬(f (i+1)=f i ∧ g (i+1)=g i) := fun hx => hn ⟨i,hi,hx⟩
      omega
  have := hx (2*K) (Nat.le_refl _)
  omega

theorem Ladder.common (u : Ladder h a K q) (v : Ladder h a K r) :
    ∃ j, j < 2*K ∧ levelStable h a q j=true ∧ levelStable h a r j=true := by
  obtain ⟨j,hj,hq,hr⟩ := simultaneous (fun j => (levels h a q j).length)
    (fun j => (levels h a r j).length) u.growth v.growth (u.count _) (v.count _)
  exact ⟨j,hj,decide_eq_true hq,decide_eq_true hr⟩

#print axioms Ladder.common
end ConstrainedForest.Cuts
