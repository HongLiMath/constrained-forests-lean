import PTCertificate
/-!
# The rounding assertion of Section 2

For a point in the box above the size threshold, output a feasible forest
within the local saving or a strictly violated inequality from the three
original families. The input consists of the graph, point and oracle.
`Instance.OriginalRow` uses actual partitions. The proof of
`Instance.Row.normalize_spec` constructs such a partition when the
internal rounder returns a triple with unused vertices.
-/
set_option autoImplicit false
namespace ConstrainedForest
open PT Instance
variable {A : PT.Library.Algorithms}
    (correct : PT.Library.Correct A) (efficient : PT.Library.Efficient A)
    (bg : Near.BenczurGoemans) {π : Planar.Drawing}
    (arrange : Planar.Arrangement π) (glue : Planar.OneSum π)
    (kpr : Planar.KPR π) (color : Rect.Asinowski)
include correct efficient bg arrange glue kpr color

theorem roundingAssertion :
    ∃ p : Program, PolynomialTime p ∧ ∀ (I : Instance) (x : I.Point),
      I.inBox x → 1 ≤ (I.N:Rat)*(gain*gain) →
      (∃ F : I.Edges,
        (∀ d, (p.run d (requirement I) (pointData I x)).out = certificate I (.inl F)) ∧
        I.feasible F ∧ I.acyclic F ∧ I.cost F ≤ (1-gain)*I.weight (I.gridPoint x)) ∨
      (∃ r : I.Row,
        (∀ d, (p.run d (requirement I) (pointData I x)).out = certificate I (.inr r)) ∧
        I.OriginalRow r ∧ r.Valid ∧ r.dot x < (r.rhs:Rat)) := by
  obtain ⟨p,time,spec⟩ := PT.separation_program
    (correct.specialize bg arrange glue kpr color) efficient.specialize
  refine ⟨p,time,?_⟩
  intro I x hx gate
  obtain ⟨u,out,h⟩ := spec I x hx gate
  cases u with
  | inl F => exact Or.inl ⟨F,out,h⟩
  | inr r => exact Or.inr ⟨r,out,h⟩

#check @ConstrainedForest.roundingAssertion
#print axioms ConstrainedForest.roundingAssertion
end ConstrainedForest
