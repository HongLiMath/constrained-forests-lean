import PartitionCertificate
import PartitionRows
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.Instance
open BSet
/-! The rounding assertion with the literal row families of the manuscript.
We separate ordinary cuts at the supplied point first. A subsequent
extended triple can therefore always be converted to a partition row. -/
variable (I : Instance)

def doublePoint (x : I.Point) : I.Point := fun e => 2*x e
def separatePoint (K : I.Point → List I.Cut) (A : I.Rounder) (x : I.Point) :
    Sum I.Edges I.Row :=
  let y := I.doublePoint x
  match I.cutSearch y (K y) with
  | some S => .inr (I.cutRow S)
  | none =>
    match A x with
    | .inl F => .inl (I.thin F)
    | .inr r => .inr (r.normalize x)

def Meets (x : I.Point) : Sum I.Edges I.Row → Prop
  | .inl F => I.feasible F ∧ I.acyclic F ∧ I.cost F ≤ (1-gain)*I.weight (I.gridPoint x)
  | .inr r => I.OriginalRow r ∧ r.Valid ∧ r.violated x

theorem double_cap (x : I.Point) (S : I.Cut) :
    I.capY (I.doublePoint x) S = 2*I.capY x S := by
  rw [I.capY_sum,I.capY_sum,←rs_smul]
  exact rs_congr (fun e _ => Rat.mul_assoc 2 (x e) _)

theorem fractional_of_cover (x : I.Point) (h : I.Covers (I.doublePoint x)) :
    I.Fractional x := by
  intro S hs
  have ht := h S hs
  rw [double_cap] at ht
  grind

theorem separate_spec {K : I.Point → List I.Cut} {A : I.Rounder}
    {x : I.Point} (hx : I.inBox x) (gate : 1 ≤ (I.N:Rat)*(gain*gain))
    (hk : I.GHFamily (I.doublePoint x) (K (I.doublePoint x)))
    (ha : I.Rounds gain A) :
    I.Meets x (I.separatePoint K A x) := by
  unfold separatePoint
  dsimp only
  cases he : I.cutSearch (I.doublePoint x) (K (I.doublePoint x)) with
  | some S =>
    have hs := List.find?_some he
    simp only [Bool.and_eq_true,decide_eq_true_eq,double_cap] at hs
    have hv : (I.cutRow S).violated x := by
      change I.capY x S < 1
      grind
    exact ⟨.cut S hs.1,I.cutRow_valid hs.1,hv⟩
  | none =>
    have hc := I.fractional_of_cover x (I.cut_complete hk he)
    have h := ha x hx gate
    cases hr : A x with
    | inl F =>
      rw [hr] at h
      have hf : I.feasible F := h.1
      obtain ⟨_,hm,ht⟩ := I.thin_spec hf
      exact ⟨hm.1,I.minimal_forest hm,
        Rat.le_trans ht (telescope gain_bounds.1 gain_bounds.2.1 h.2)⟩
    | inr r =>
      rw [hr] at h
      obtain ⟨hl,hv⟩ := Row.normalize_spec (r:=r) hx hc h.1 h.2
      exact ⟨hl,hl.valid,hv⟩

theorem Subroutines.External.separates {R : Subroutines} (hr : R.External)
    {x : I.Point} (hx : I.inBox x) (gate : 1 ≤ (I.N:Rat)*(gain*gain)) :
    I.Meets x (I.separatePoint (R.trees I) (R.round I) x) :=
  I.separate_spec hx gate (hr.cutTree _ _ (fun e => Rat.mul_nonneg
    (show (0:Rat) ≤ 2 by decide) (hx e).1)) (hr.rounds I)
#print axioms Subroutines.External.separates
end ConstrainedForest.Instance
