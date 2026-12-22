import FractionalProgram
/-!
# A constant improvement over two for constrained forests with proper requirements

The two entry points are `ConstrainedForest.theorem1` and
`ConstrainedForest.fractional`. Check both from a fresh directory with
`python build.py --target ApproximationTheorem` and Lean 4.25.2.

* `Main` defines `Instance`, feasibility, acyclicity, the constants and
  the outer analysis. The conditions of the intermediate trace theorem
  there are discharged in the construction leading to `ConstrainedForests`.
* `FractionalRounding` proves the bound against a feasible point of the
  relaxation. `Verified` and `FractionalProgram` add polynomial time.
* `ExternalLibrary` records the exact hypotheses for seven independent
  algorithms. These are the Gomory–Hu cut tree, minimum source side,
  one Mader split, rational covering LP, maximum matching with the
  Edmonds bound, convex recovery by optimization and an Euler tour.
  Their uniform time bounds use the same program calculus throughout.
  The remaining geometric hypotheses are the Benczúr–Goemans polygon
  and count results, planar arrangement distances, planarity of vertex
  sums, the KPR diameter bound and the Asinowski et al. coloring result
  for bottomless rectangles. No graph-specific certificate is an input.
* `OracleMachine` specifies finite deterministic programs and the charge
  for each operation. The parameter `d` changes only the charge. The
  program is fixed before `d` and the instance are given. `InputLength`
  counts vertices, edges and binary lengths of prices. The input
  `binaryData` includes the endpoints. The only access to requirements
  is through the value oracle `requirement` on bit vectors.

See the theorem parameters for all assumptions. The axiom reports at
the end check the Lean foundations used by the proofs.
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

/-- Theorem 1. The output is an infeasibility flag or an acyclic feasible
edge set. The comparison is simultaneous over all feasible sets. -/
theorem theorem1 :
    1 ≤ 2-(1/2:Rat)^(10^39:Nat) ∧ 2-(1/2:Rat)^(10^39:Nat) < 2 ∧
    ∃ p : Program, ∀ d : Nat, ∃ C k : Nat, ∀ I : Instance,
      let t := p.run d (requirement I) (binaryData I)
      t.work ≤ C*(inputLength I+1)^k ∧
      (t.out = answer I none ↔ ¬∃ G, I.feasible G) ∧
      ((∃ G, I.feasible G) → ∃ F : I.Forest,
        t.out = answer I (some F) ∧ I.feasible F.edges ∧ I.acyclic F.edges ∧
          ∀ G, I.feasible G → I.cost F.edges ≤ (2-(1/2:Rat)^(10^39:Nat))*I.cost G) :=
  PT.main (correct.specialize bg arrange glue kpr color) efficient.specialize

/-- Rounding a supplied point. Its validity is a premise of the bound.
The program sees only the graph, the point and the value oracle. -/
theorem fractional :
    ∃ p : Program, PolynomialTime p ∧ ∀ (I : Instance) (x : I.Point), I.Relaxation x →
      ∃ F : I.Forest, (∀ d, (p.run d (requirement I) (pointData I x)).out = answer I (some F)) ∧
        I.feasible F.edges ∧ I.acyclic F.edges ∧
          I.cost F.edges ≤ (2-(1/2:Rat)^(10^39:Nat))*I.weight x :=
  PT.fractional_program (correct.specialize bg arrange glue kpr color) efficient.specialize

#check @ConstrainedForest.theorem1
#check @ConstrainedForest.fractional
#print axioms ConstrainedForest.theorem1
#print axioms ConstrainedForest.fractional
end ConstrainedForest
