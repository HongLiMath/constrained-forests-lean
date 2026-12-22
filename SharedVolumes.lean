import TrimLayout
/-! Summing the shared capacity to the children of a disjoint block counts every link exactly once. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {q : Branch I.n} {P A B C : I.Cut} {U V S : Position I}
    {s : I.Site} {y : I.Point} {t e : Rat}

theorem joined_two {α : Type} {X Y : BSet α} (hd : disj X Y) (a b : α) :
    ind (joins X Y a b) = ind (X a) * ind (Y b) + ind (X b) * ind (Y a) := by
  have h1 := hd a
  unfold joins
  cases ha : X a <;> cases hb : X b <;> cases hc : Y a <;> cases he : Y b <;>
    first | decide +kernel | grind

theorem joined_sum (hd : Division P U) (hi : disj A P) (a b : Node I.n) :
    rs U (fun B => ind (joins (up A) (up B) a b)) = ind (joins (up A) (up P) a b) := by
  rw [joined_two (up_disj hi),←hd.up_count,←hd.up_count,←rs_smul,←rs_smul,←rs_add]
  apply rs_congr
  intro B hb
  have he : disj A B := fun x hx => Bool.eq_false_iff.mpr fun h' =>
    Bool.noConfusion ((hi x hx).symm.trans (hd.below B hb x h'))
  exact joined_two (up_disj he) a b

theorem shared_sum (hd : Division P U) (hi : disj A P) :
    rs U (H.shared d M A) = H.shared d M A P := by
  unfold shared evaluate
  rw [rs_swap]
  apply rs_congr
  intro e _
  rw [rs_smul,joined_sum hd hi]

def pairMass (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (A B : I.Cut) :=
  if A=B then 0 else H.shared d M A B

theorem pair_diag (A : I.Cut) : H.pairMass d M A A=0 := if_pos rfl
theorem pair_symm (A B : I.Cut) : H.pairMass d M A B=H.pairMass d M B A := by
  simp only [pairMass,eq_comm (a:=A) (b:=B),H.shared_symm d M A B]
end ConstrainedForest.Instance.TrailSystem
