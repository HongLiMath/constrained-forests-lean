import Laminar
import Recursion
/-! The special-purpose separation argument of Section 2.
Only the ordinary rooted cut-tree conclusion is delegated to Gomory--Hu. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def capY (y : I.Point) (S : I.Cut) : Rat := (I.cutRow S).dot y

theorem capY_sum (y : I.Point) (S : I.Cut) :
    I.capY y S = rs (List.finRange I.m) (fun e => y e*ind (I.cutBit S e)) := by
  simp only [capY,cutRow,Row.dot,bit_cast]

theorem capY_boundary (y : I.Point) (S : I.Cut) : I.capY y S = I.boundaryMass S y := by
  rw [I.capY_sum]
  apply rs_congr
  intro e _
  unfold chargeOn
  cases I.cutBit S e <;> simp

theorem capY_nonnegative {y : I.Point} (hy : ∀ e, 0 ≤ y e) (S : I.Cut) :
    0 ≤ I.capY y S := by
  rw [I.capY_sum]
  exact rs_nonneg (fun e _ => Rat.mul_nonneg (hy e) (ind_nonneg _))

theorem capY_comp (y : I.Point) (S : I.Cut) : I.capY y (compl S) = I.capY y S := by
  rw [capY_sum,capY_sum]
  apply rs_congr
  intro e _
  unfold cutBit compl
  cases S (I.left e) <;> cases S (I.right e) <;> rfl

theorem capY_full (y : I.Point) : I.capY y all = 0 := by
  rw [I.capY_sum]
  apply rs_eq_zero
  intro e _
  simp [cutBit,all]

def Covers (y : I.Point) : Prop := ∀ S, I.f S = true → 2 ≤ I.capY y S

def support (y : I.Point) : I.Edges := fun e => decide (0 < y e)

theorem support_feasible {y : I.Point} (h : I.Covers y) : I.feasible (I.support y) := by
  intro S hs
  have hcap := h S hs
  rw [I.capY_sum] at hcap
  obtain ⟨e,_,he⟩ := rs_pos (xs:=List.finRange I.m)
    (f:=fun e => y e*ind (I.cutBit S e)) (by grind)
  cases hc : I.cutBit S e with
  | false => rw [hc,ind_false,Rat.mul_zero] at he; grind
  | true =>
    rw [hc,ind_true,Rat.mul_one] at he
    exact ⟨e,decide_eq_true he,(I.cutBit_iff _ _).mp hc⟩

theorem support_zero {y : I.Point} (h : I.Covers y) :
    ∀ v, I.f ((I.components (I.support y)).cell v) = false :=
  (I.feasible_components _).mp (I.support_feasible h)

/-- The rooted fundamental sides of a Gomory--Hu tree. A pair is
separated by a side attaining the ordinary (unconstrained) minimum cut
for that pair. No condition here refers to requirements on the sides. -/
structure GHFamily (y : I.Point) (xs : List I.Cut) : Prop where
  size : xs.length ≤ I.n
  rooted : laminar xs
  pair : ∀ u v, u ≠ v → ∃ A ∈ xs, A u ≠ A v ∧
    ∀ S, S u ≠ S v → I.capY y A ≤ I.capY y S

def cutSearch (y : I.Point) (xs : List I.Cut) : Option I.Cut :=
  xs.find? (fun S => I.f S && decide (I.capY y S < 2))

theorem cut_hit {xs : List I.Cut} {y : I.Point} {A : I.Cut}
    (h : I.cutSearch y xs = some A) :
    I.PaperRow (I.cutRow A) ∧ (I.cutRow A).dot y < 2*((I.cutRow A).rhs:Rat) := by
  have hhit := List.find?_some h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hhit
  refine ⟨.cut _ hhit.1,?_⟩
  change I.capY y A < 2*((1:Nat):Rat)
  simpa using hhit.2

theorem cut_complete {xs : List I.Cut} {y : I.Point} (T : I.GHFamily y xs)
    (h : I.cutSearch y xs = none) : I.Covers y := by
  intro S hS
  apply Classical.byContradiction
  intro hn
  let small := xs.filter (fun A => decide (I.capY y A < 2))
  have hsub : ∀ A ∈ small, A ∈ xs ∧ I.capY y A < 2 := by
    intro A ha
    simpa only [small,List.mem_filter,decide_eq_true_eq] using ha
  have hr : laminar small :=
    fun A ha B hb => T.rooted A (hsub A ha).1 B (hsub B hb).1
  have hz : ∀ A ∈ small, I.f A = false := by
    intro A ha
    have hh := List.find?_eq_none.mp h A (hsub A ha).1
    have hh' := (hsub A ha).2
    simp [hh'] at hh
    exact hh
  have hsep : ∀ u v, S u ≠ S v → ∃ A ∈ small, A u ≠ A v := by
    intro u v huv
    obtain ⟨A,ha,hs,hmin⟩ := T.pair u v (by intro he; subst v; contradiction)
    have hle := hmin S huv
    exact ⟨A,List.mem_filter.mpr ⟨ha,decide_eq_true (by grind)⟩,hs⟩
  have zero := atom_union_zero I.proper hr hz hsep
  grind

theorem cut_search_iff {xs : List I.Cut} {y : I.Point} (T : I.GHFamily y xs) :
    I.cutSearch y xs = none ↔ I.Covers y := by
  refine ⟨I.cut_complete T,?_⟩
  intro h
  unfold cutSearch
  apply List.find?_eq_none.mpr
  intro S _ hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  have := h S hh.1
  grind

abbrev CutTrees := (J : Instance) → J.Point → List J.Cut
def GomoryHu (trees : CutTrees) : Prop :=
  ∀ (J : Instance) (y : J.Point), (∀ e, 0 ≤ y e) → J.GHFamily y (trees J y)

def guarded (trees : CutTrees) (base : Rule) : Rule :=
  fun J y => match J.cutSearch y (trees J y) with
    | .some A => .separate (J.cutRow A)
    | .none => base J y

def CoveredGoal (g : Rat) (base : Rule) : Prop :=
  ∀ (J : Instance) (y : J.Point), J.normal y → 1 ≤ (J.N:Rat)*(g*g) →
    ¬J.feasible nil → J.Covers y → J.Justified g y (base J y)

theorem guard_correct {g : Rat} {base : Rule} {trees : CutTrees}
    (gh : GomoryHu trees) (h : CoveredGoal g base) : LocalGoal g (guarded trees base) := by
  intro J y hy hsize hne
  unfold guarded
  cases ho : J.cutSearch y (trees J y) with
  | some A => exact J.cut_hit ho
  | none => exact h J y hy hsize hne (J.cut_complete (gh J y (J.normal_nonneg hy)) ho)

end ConstrainedForest.Instance
