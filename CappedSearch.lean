import NearComplete
/-! Bounded implementation of the prefix search. The near-cut bound ensures that the explicit storage limit is never active on suitable graphs. -/
set_option autoImplicit false
namespace ConstrainedForest.Near
open Planar Off BSet
variable {n : Nat} (P : Mask n) (G : Graph n) (C : CutSolver (Node n)) (a : Fin n)
abbrev Candidates (n : Nat) := List (Fin n) × List (Mask n)
def initial : Candidates n := ([],propose P G C a [])
def push (i : Fin n) (r : Candidates n) : Candidates n :=
  let xs := uniq (r.2.flatMap fun X =>
    let t := r.1.map fun j => (j,X j)
    propose P G C a ((i,false)::t) ++ propose P G C a ((i,true)::t))
  (i::r.1,xs.take ((n+1)^2))
def table (is : List (Fin n)) := is.foldr (push P G C a) (initial P G C a)
def capped := uniq ((List.finRange n).flatMap fun j => (table P G C j (List.finRange n)).2)

variable {P G}
theorem table_eq (hg : Suitable P G) (hb : BenczurGoemans) (hn : ∃ i, P i = true)
    (is : List (Fin n)) : table P G C a is = (is,stage P G C a is) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change push P G C a i (table P G C a is) = _
    rw [ih]
    change (i::is,(stage P G C a (i::is)).take ((n+1)^2)) = _
    rw [List.take_of_length_le (stage_bound hg hb hn C a _)]

theorem capped_eq (hg : Suitable P G) (hb : BenczurGoemans) (hn : ∃ i, P i = true) :
    capped P G C = enumerate P G C := by
  simp only [capped,enumerate,table_eq C _ hg hb hn]
end ConstrainedForest.Near
