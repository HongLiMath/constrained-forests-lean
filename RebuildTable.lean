import ReplaceAll
/-! A bottom-up table reconstructs preorder without enumerating paths. Values are size capped. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

abbrev TreeTable (n : Nat) := List (Mask n × Book n)

def readTree (E : TreeTable n) (A : Mask n) :=
  match E.find? (fun e => decide (e.1=A)) with
  | some e => e.2
  | none => []

def makeEntry (m : Nat) (E : TreeTable n) (q : Branch n) :=
  (q.top,(q::q.kids.flatMap (readTree E)).take m)

def traversal (D : Book n) : Nat → TreeTable n
  | 0 => []
  | k+1 =>
    let E := traversal D k
    D.map (makeEntry D.length E)

def rebuild (D : Book n) (P : Mask n) := readTree (traversal D n) P

variable {D : Book n} {j : Nat}

theorem traverse_empty (he : ∀ q ∈ D, q.top ≠ A) (j : Nat) :
    readTree (traversal D j) A = [] := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [traversal,readTree]
    split
    next e hs =>
      have hx := List.find?_some hs
      simp only [decide_eq_true_iff] at hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hs)
      exact False.elim (he q hq hx)
    next => rfl

theorem traverse_step (hq : q ∈ D) (he : ∀ r ∈ D, r.top = q.top → r=q) (j : Nat) :
    readTree (traversal D (j+1)) q.top =
      (q::q.kids.flatMap (readTree (traversal D j))).take D.length := by
  rw [traversal,readTree]
  split
  next e hs =>
    have hx := List.find?_some hs
    simp only [decide_eq_true_iff] at hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hs)
    rw [he r hr hx]
    rfl
  next hs =>
    have hh := List.find?_eq_none.mp hs (makeEntry D.length (traversal D j) q)
      (List.mem_map.mpr ⟨q,hq,rfl⟩)
    simp [makeEntry] at hh
end ConstrainedForest.Strata
