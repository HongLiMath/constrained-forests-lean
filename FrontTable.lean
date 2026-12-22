import ComposeDivision
/-! Compute the nearest retained descendants in parallel bottom-up rounds. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

abbrev FrontTable (n : Nat) := List (Mask n × List (Mask n))

def readFront (E : FrontTable n) (A : Mask n) : List (Mask n) :=
  match E.find? (fun e => decide (e.1=A)) with
  | some e => e.2
  | none => [A]

def nextFront (keep : Mask n → Bool) (E : FrontTable n) (q : Branch n) :=
  (q.top, if keep q.top then [q.top] else (q.kids.flatMap (readFront E)).take n)

def stages (keep : Mask n → Bool) (D : Book n) : Nat → FrontTable n
  | 0 => []
  | j+1 =>
    let E := stages keep D j
    D.map (nextFront keep E)

def frontier (keep : Mask n → Bool) (D : Book n) := readFront (stages keep D n)
def widen (keep : Mask n → Bool) (D : Book n) (q : Branch n) : Branch n :=
  ⟨q.top,q.kids.flatMap (frontier keep D),q.p⟩

variable {D : Book n} {keep : Mask n → Bool}
theorem read_empty (keep : Mask n → Bool) (j : Nat) (ha : ∀ q ∈ D, q.top ≠ A) :
    readFront (stages keep D j) A = [A] := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [stages,readFront]
    split
    next e he =>
      have hx := List.find?_some he
      simp only [decide_eq_true_iff] at hx
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
      exact False.elim (ha _ hq hx)
    next => rfl

theorem read_step (h : History u P D) (hq : q ∈ D) (keep : Mask n → Bool) (j : Nat) :
    readFront (stages keep D (j+1)) q.top =
      if keep q.top then [q.top] else
        (q.kids.flatMap (readFront (stages keep D j))).take n := by
  rw [stages,readFront]
  split
  next e he =>
    have hx := List.find?_some he
    simp only [decide_eq_true_iff] at hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
    rw [h.top_inj hq hr hx]
    rfl
  next he =>
    have hh := List.find?_eq_none.mp he (nextFront keep (stages keep D j) q)
      (List.mem_map.mpr ⟨q,hq,rfl⟩)
    simp [nextFront] at hh
end ConstrainedForest.Strata
