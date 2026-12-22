import BinaryIncrement
/-! Extract the two end pieces of a nonbranching family of splits by two finite minimizations. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


variable {D X Y Z : Mask n}

def farEnds (V : List (Mask n)) (D : Mask n) :=
  V.filter (fun X => coveredBy X (compl D))
def firstEnd (V : List (Mask n)) := (argmin ConstrainedForest.mass V).getD nil
def lastEnd (V : List (Mask n)) := firstEnd (farEnds V (firstEnd V))

structure LineSplits (A : Mask n) (V : List (Mask n)) : Prop where
  live : ∀ X ∈ V, Live X
  below : ∀ X ∈ V, sub X A
  flip : ∀ X ∈ V, diff A X ∈ V
  compatible : ∀ X ∈ V, ∀ Y ∈ V, sub X Y ∨ sub Y X ∨ disj X Y ∨ cup X Y=A
  no_branch : ∀ X ∈ V, ∀ Y ∈ V, ∀ Z ∈ V, disj X Y → disj X Z → disj Y Z → False

theorem farEnds_iff : X ∈ farEnds V D ↔ X ∈ V ∧ disj X D := by
  simp only [farEnds,List.mem_filter,covered_iff,sub,compl,Bool.not_eq_true',disj]

theorem first_spec (hv : ∃ Y, Y ∈ V) :
    firstEnd V ∈ V ∧ ∀ X ∈ V, sub X (firstEnd V) → sub (firstEnd V) X := by
  obtain ⟨B,hb⟩ := argmin_exists (w:=ConstrainedForest.mass) hv
  obtain ⟨hm,hh⟩ := argmin_spec hb
  unfold firstEnd
  rw [hb]
  refine ⟨hm,fun X hx hs => card_reverse hs ?_⟩
  have hw := hh X hx
  rw [mass_card,mass_card] at hw
  exact_mod_cast hw

theorem diff_disjoint (A X : Mask n) : disj (diff A X) X := by
  intro i hi
  simp [diff] at hi
  exact hi.2

theorem reverse_diff (h : sub X A) : diff A (diff A X)=X := by
  funext i
  have := h i
  unfold diff
  cases ha : A i <;> cases hx : X i <;> first | rfl | grind
end ConstrainedForest.Strata
