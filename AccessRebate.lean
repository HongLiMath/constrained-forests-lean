import GreenInk
/-! Subtract one unit for each physical edge incident with the exterior.
The remaining access contribution is nonpositive and is stable under a
change of the inside color. -/
set_option autoImplicit false
namespace ConstrainedForest
open Paint BSet Off
variable {β : Type} {n : Nat}
def shade (C : Fin n → β) (o : β) (a : Node n) := a.elim o C
def touch (a b : Node n) := ind (up all a != up all b)
def rebate (w : β → β → Rat) (C : Fin n → β) (o : β) (a b : Node n) :=
  touch a b * (w (shade C o a) (shade C o b) - 1)
theorem touch_symm (a b : Node n) : touch a b = touch b a := by rw [touch,touch,bne_comm]
variable {w : β → β → Rat}
theorem Paint.Test.rebate_symm (hw : Test w) (C : Fin n → β) (o : β) (a b : Node n) :
    rebate w C o a b = rebate w C o b a := by
  rw [rebate,rebate,touch_symm,hw.symm]
theorem Paint.Test.discount (hw : Test w) (C : Fin n → β) (o : β) (a b : Node n) :
    rebate w C o a b ≤ 0 := by
  unfold rebate
  have hh := Rat.mul_le_mul_of_nonneg_left (hw.top (shade C o a) (shade C o b))
    (show 0 ≤ touch a b from ind_nonneg _)
  grind

namespace Instance
variable (I : Instance) (K : I.Cut) (C : I.Vertex → β) (o : β)
def outsideBit (e : Fin I.m) := touch (I.portNode K (I.left e)) (I.portNode K (I.right e))
def discount (w : β → β → Rat) (e : Fin I.m) :=
  rebate w C o (I.portNode K (I.left e)) (I.portNode K (I.right e))
def feeOn (w : β → β → Rat) (e : Fin I.m) :=
  w (shade C o (I.portNode K (I.left e))) (shade C o (I.portNode K (I.right e)))

variable {I K} {a b : Node I.n} {e : Fin I.m} {y : I.Point}
theorem outside_bit (K : I.Cut) (e : Fin I.m) :
    I.outsideBit K e = ind (I.cutBit K e) := by
  have hh := I.atom_hit K (up all) e
  rw [outside_up,show cap K all = K by funext u; simp [cap,all]] at hh
  exact hh

theorem discount_step (hw : Test w) (he : I.traverses K y a e b) :
    I.discount K C o w e = rebate w C o a b := by
  rcases he.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact hw.rebate_symm _ _ _ _
theorem discount_nonpos (hw : Test w) (K : I.Cut) (es : List (Fin I.m)) :
    rs es (I.discount K C o w) ≤ 0 := by
  rw [← rs_zero es]
  exact rs_mono (fun _ _ => hw.discount _ _ _ _)

def interior (C : I.Vertex → β) (w : β → β → Rat) (i : Leg I.Vertex) := w (C i.x) (C i.y)
theorem fee_step (hw : Test w) (he : I.traverses K y a e b) :
    I.feeOn K C o w e = rs (I.singleLeg a b (I.paid K e)) (interior C w) +
      I.outsideBit K e + I.discount K C o w e := by
  have hh : I.feeOn K C o w e = w (shade C o a) (shade C o b) ∧
      I.outsideBit K e = touch a b := by
    rcases he.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    · exact ⟨hw.symm _ _,touch_symm _ _⟩
  rw [hh.1,hh.2,discount_step C o hw he]
  cases a <;> cases b <;>
    simp [singleLeg,interior,rebate,touch,up,all,shade,hw.diag] <;> grind

theorem fee_sequence {T : BSet (Node I.n)} {es : List (Fin I.m)}
    (hw : Test w) (ht : Sequence (I.traverses K y) T a es b) :
    rs es (I.feeOn K C o w) = rs (I.readMarks K a es) (interior C w) +
      rs es (I.outsideBit K) + rs es (I.discount K C o w) := by
  induction ht with
  | one he =>
    rw [I.read_step he,readMarks,List.append_nil]
    simp only [rs_cons,rs_nil,Rat.add_zero,fee_step C o hw he]
  | more he _ _ ih =>
    rw [rs_cons,I.read_step he,rs_append,rs_cons,rs_cons,fee_step C o hw he,ih]
    grind
end Instance
end ConstrainedForest
