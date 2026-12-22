import LargeLayout
/-! Evaluate a sum on original children under a union by one representative per child. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

def hitsAt (A B : Mask n) : Bool :=
  match (List.finRange n).find? A with
  | none => false
  | some x => B x

def tipMass (V : List (Mask n)) (f : Mask n → Rat) (B : Mask n) :=
  rs V (fun A => ind (hitsAt A B)*f A)

theorem live_point (ha : Live A) :
    ∃ x, A x = true ∧ ∀ B, hitsAt A B = B x := by
  cases he : (List.finRange n).find? A with
  | some x => exact ⟨x,List.find?_some he,by simp [hitsAt,he]⟩
  | none =>
    obtain ⟨x,hx⟩ := ha
    have hh := List.find?_eq_none.mp he x (mem_all x)
    simp [hx] at hh

namespace Division
variable (hd : Division P V)
include hd
theorem tip_top (f : Mask n → Rat) : tipMass V f P = rs V f := by
  apply rs_congr
  intro A ha
  obtain ⟨x,hx,he⟩ := live_point (hd.live _ ha)
  simp [he,hd.below _ ha x hx]

theorem tip_kid (f : Mask n → Rat) (ha : A ∈ V) : tipMass V f A = f A := by
  unfold tipMass
  rw [rs_single hd.unique ha]
  · obtain ⟨x,hx,he⟩ := live_point (hd.live _ ha)
    simp [he,hx]
  · intro C hc hn
    obtain ⟨x,hx,he⟩ := live_point (hd.live _ hc)
    simp [he,hd.disjoint hc ha hn x hx]

theorem tip_split (U : List (Mask n)) (f : Mask n → Rat) :
    rs V (tipMass U f) = tipMass U f P := by
  unfold tipMass
  rw [rs_swap V U (fun B A => ind (hitsAt A B) * f A)]
  apply rs_congr
  intro A _
  rw [rs_mul]
  unfold hitsAt
  cases (List.finRange n).find? A with
  | none => simp
  | some x => exact congrArg (· * f A) (hd.count x)
end Division
end ConstrainedForest.Strata
