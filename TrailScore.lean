import AccessWalk
/-! The signed comparison on one trail, including trails with no
terminal end. Only the term for exterior incidences remains to be summed. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal Off
variable {I : Instance} {β : Type} (A : Palette I β) (H : I.TrailSystem)
    (d : Table I.n) (o : β) (w : β → β → Rat) (p : Trail I)
def base (a : I.Vertex) := A.physical H d (.site a)
def target := w (shade A.terminal o p.src) (shade A.terminal o p.dst)
def forecast := if H.anyGreen d p then A.target o w p else touch p.src p.dst * A.target o w p
def response := A.score H d p w + rs p.marks (I.outsideBit H.K) +
  rs p.marks (I.discount H.K (A.base H d) o w)
def leakage := rs p.marks (I.outsideBit H.K) - touch p.src p.dst

variable {A H d w p} {y : I.Point} (h : A.Fits H d w) (hc : H.Placed d y)
    (hp : p ∈ H.G)
include h hc hp
theorem Fits.correct :
    rebate w (A.base H d) o p.src p.dst =
    touch p.src p.dst * A.target o w p - touch p.src p.dst := by
  by_cases he : p.src = p.dst
  · simp [rebate,he,touch]; decide +kernel
  have ht : ∀ x, marked H.P x = true →
      shade (A.base H d) o x = shade A.terminal o x := by
    rintro (_|a) ha
    · rfl
    · exact h.terminal hc ha
  obtain ⟨ha,hb⟩ := hc.complete _ hp he
  rw [rebate,ht _ ha,ht _ hb,target]
  grind

variable [DecidableEq β]
theorem Fits.signed (hw : Test w) :
    A.response H d o w p ≤ A.forecast H d o w p +
      5*A.total H d p + 3*A.damage H d p + leakage H p := by
  unfold response forecast leakage
  cases he : H.anyGreen d p with
  | true =>
    obtain ⟨j,hj,hg⟩ := List.any_eq_true.mp he
    obtain ⟨_,k,hk,_⟩ := own_iff.mp (green_iff.mp hg).2.1
    have ht := h.green_path hw hc hp hj hg hk
    have hx := discount_nonpos (I:=I) (A.base H d) o hw H.K p.marks
    obtain ⟨ha,hb⟩ := label_iff.mp hk
    simp only [if_true,target,ha,hb,shade,Option.elim,touch,up,BSet.all,bne_self_eq_false,
      ind_false]
    grind
  | false =>
    have hi := h.quiet_path hc hp he
    have hz := hc.access_bound hw (A.base H d) o (hc.trace _ hp)
    rw [h.correct o hc hp] at hz
    have hr : changes (I.readMarks H.K p.src p.marks) (A.base H d) ≤ A.score H d p ink :=
      H.suppress d p (plain β) (A.physical H d) (H.tape p) 0
    have ht : A.score H d p w ≤ A.score H d p ink :=
      rs_mono (fun _ _ => hw.bound _ _)
    have hn := A.total_nn H d p
    have hm := A.damage_nn H d p
    simp only [Bool.false_eq_true,if_false]
    grind

omit h [DecidableEq β] in
theorem suppressed (A : Palette I β) (hw : Charge w) :
    Wire.value (I.feeOn H.K (A.base H d) o w) p ≤ A.response H d o w p := by
  rw [Wire.value,fee_sequence (A.base H d) o hw.toTest (hc.trace p hp),response]
  exact Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr
    (H.suppress d p hw (A.physical H d) (H.tape p) 0))
end ConstrainedForest.Instance.TrailSystem.Palette
