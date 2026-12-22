import AccessRebate
/-! A terminal access edge can move along the internal part of its
trail. The change of the signed test costs at most twice its variation. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint Kruskal Off
variable {β : Type} [DecidableEq β] {I : Instance} {H : I.TrailSystem} {d : Table I.n}
    {y : I.Point} {w : β → β → Rat} {a b : Node I.n} {es : List (Fin I.m)}
    (h : H.Placed d y) (hw : Test w) (C : I.Vertex → β) (o : β)
include h hw
theorem Placed.access_bound (ht : Sequence (I.traverses H.K y) (marked H.P) a es b) :
    rs es (I.discount H.K C o w) ≤ rebate w C o a b + 2*changes (I.readMarks H.K a es) C := by
  induction ht with
  | @one a b e he =>
    rw [rs_cons,rs_nil,Rat.add_zero,discount_step C o hw he]
    exact (show ∀ x y : Rat, 0 ≤ y → x ≤ x+2*y by intros; grind) _ _ (changes_nn _ _)
  | @more a u b e es he hu hs ih =>
    have hn := changes_nn (I.readMarks H.K a (e::es)) C
    have ho := discount_nonpos (I:=I) C o hw H.K (e::es)
    cases u with
    | none => contradiction
    | some i =>
      cases a <;> cases b
      · simp only [rebate,touch,up,bne_self_eq_false,ind_false,Rat.zero_mul,Rat.zero_add]
        exact Rat.le_trans ho (Rat.mul_nonneg (by decide +kernel) hn)
      · rename_i j
        have hz := discount_nonpos (I:=I) C o hw H.K es
        have ha := along (h.chain_walk hs rfl rfl) C
        have hm := hw.move (C i) (C j) o
        rw [hw.symm _ o,hw.symm (C j) o] at hm
        rw [rs_cons,discount_step C o hw he,I.read_step he]
        simp [rebate,touch,up,BSet.all,shade,singleLeg]
        grind
      · rename_i j
        have hm := hw.move (C i) (C j) o
        rw [ink_comm] at hm
        rw [rs_cons,discount_step C o hw he,I.read_step he,changes_add]
        simp [rebate,touch,up,BSet.all,shade,singleLeg,changes,line] at ih ⊢
        grind
      · simp [rebate,touch,up,BSet.all]
        exact Rat.le_trans ho (Rat.mul_nonneg (by decide +kernel) hn)
end ConstrainedForest.Instance.TrailSystem
