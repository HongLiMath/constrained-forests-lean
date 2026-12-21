import Axis
/-! The horizontal and height cut deficits and the nonnegative price
unaccounted for by coordinate differences. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
namespace Instance
variable (I : Instance)
theorem p_compl (U X : I.Cut) (y : I.Point) :
    I.pCut U y (compl X) = I.pCut U y X := by
  rw [I.p_within,I.p_within,I.capY_comp]

theorem p_empty (U : I.Cut) (y : I.Point) : I.pCut U y nil = 0 := by
  apply rs_eq_zero
  intro e _
  simp [nil,cutBit]

theorem out_const (U : I.Cut) (y : I.Point) (a : Rat) :
    I.outsideSum U y (fun _ => a) = I.boundaryMass U y*a := by
  unfold outsideSum boundaryMass boundary
  rw [← rs_mul]
  apply rs_congr
  intro e _
  unfold chargeOn
  split <;> simp [Rat.mul_comm]

theorem out_congr (U : I.Cut) (y : I.Point) {f g : I.Coord}
    (h : ∀ u, U u = true → f u = g u) :
    I.outsideSum U y f = I.outsideSum U y g := by
  apply rs_congr
  intro e _
  unfold chargeOn
  split
  next he => dsimp only; rw [h _ (I.port_mem (F:=all) ⟨rfl,he⟩)]
  next => rfl
theorem out_add (U : I.Cut) (y : I.Point) (f g : I.Coord) :
    I.outsideSum U y (fun u => f u+g u) = I.outsideSum U y f+I.outsideSum U y g := by
  unfold outsideSum
  rw [I.across_eq,I.across_eq,I.across_eq,pair_add]
theorem in_add (U : I.Cut) (y c d : I.Point) :
    I.insideSum U y (fun e => c e+d e) = I.insideSum U y c+I.insideSum U y d := by
  rw [I.within_eq,I.within_eq,I.within_eq,pair_add]
theorem in_sub (U : I.Cut) (y c d : I.Point) :
    I.insideSum U y (fun e => c e-d e) = I.insideSum U y c-I.insideSum U y d := by
  rw [I.within_eq,I.within_eq,I.within_eq,pair_sub]

namespace Site
variable {I : Instance} (w : I.Site)

def p := I.pCut w.U w.y
def aPort := I.aCut w.U w.y
def horLoss (f : I.Coord) (s : Rat) := w.p (above f s) - below w.diam s * (w.r/2)
def htLoss (s : Rat) := w.p (above w.ht s) - w.aPort (above w.ht s)
def toll (e : Fin I.m) := w.finish.d e - (I.variation w.hor e + I.variation w.ht e)
def unspent := I.insideSum w.U w.y w.toll
def heightBill := I.outsideSum w.U w.y w.ht
def spans (X : I.Cut) : Prop := (∃ a, w.P a = true ∧ X a = true) ∧ (∃ b, w.P b = true ∧ X b = false)

theorem rev_variation : I.variation w.rev = I.variation w.hor := by
  funext e
  unfold variation rev gap
  split
  next hl =>
    split
    next hr =>
      have h' : w.hor (I.right e) ≤ w.hor (I.left e) := by grind
      rw [Rat.le_antisymm hr h']
      grind
    next => grind
  next hl =>
    rw [if_pos (show w.hor (I.left e) ≤ w.hor (I.right e) by grind)]
    grind

theorem bill_pair : w.bill w.l + w.bill w.z = w.r*w.diam + 2*w.heightBill := by
  unfold bill heightBill
  rw [← I.out_add]
  have he : I.outsideSum w.U w.y (fun u => w.res w.l u + w.res w.z u) =
      I.outsideSum w.U w.y (fun u => w.diam + (w.ht u+w.ht u)) := by
    apply I.out_congr
    intro u hu
    obtain ⟨hl,hr⟩ := w.axis_eq hu
    unfold rev at hr
    grind
  rw [he,I.out_add,I.out_const,I.out_add]
  unfold r
  grind

namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem span_bounds {X : I.Cut} (hx : w.spans X) :
    thresholdCF ≤ w.p X + w.aPort X ∧ thresholdCF ≤ w.p X + w.r - w.aPort X := by
  obtain ⟨⟨a,ha,ha'⟩,b,hb,hb'⟩ := hx
  have hh := I.split_bounds h.chosen.minimum ha hb ha' hb'
  rw [I.capY_boundary] at hh
  exact hh

omit h in
theorem half_cut_aux {r t p a : Rat} (hh : t ≤ p+a ∧ t ≤ p+r-a) (hr : r < t) :
    r/2 ≤ p := by have := twice_half r; grind

theorem half_cut {X : I.Cut} (hx : w.spans X) : w.r/2 ≤ w.p X := by
  exact half_cut_aux (h.span_bounds hx) h.cut_lt

theorem span_level {f : I.Coord} (hf : f = w.hor ∨ f = w.rev) {s : Rat}
    (hl : 0 ≤ s) (hr : s < w.diam) : w.spans (above f s) := by
  obtain ⟨hp,hq,_⟩ := h.diameter_spec
  rcases hf with rfl | rfl
  · exact ⟨⟨_,hq,by simp [above,h.right_end.1,hr]⟩,_,hp,by simp [above,h.left_end.1]; grind⟩
  · exact ⟨⟨_,hp,by simp [above,h.left_end.2.2,hr]⟩,_,hq,by simp [above,h.right_end.2.2]; grind⟩

theorem hor_loss_nonneg {f : I.Coord} (hf : f = w.hor ∨ f = w.rev) {s : Rat}
    (hl : 0 ≤ s) : 0 ≤ w.horLoss f s := by
  unfold horLoss below
  by_cases hs : s < w.diam
  · rw [decide_eq_true hs,ind_true,Rat.one_mul]
    have := h.half_cut (h.span_level hf hl hs)
    grind
  · rw [decide_eq_false hs,ind_false,Rat.zero_mul]
    have hp : 0 ≤ w.p (above f s) := I.p_nonneg h.nonneg _ _
    grind

theorem ht_loss_nonneg {s : Rat} (hl : 0 ≤ s) : 0 ≤ w.htLoss s := by
  have ha : above w.ht s w.l = false := by simp [above,h.left_end.2.1]; grind
  have hb : w.aPort (above w.ht s) ≤ w.p (above w.ht s) :=
    I.p_dominates h.chosen.minimum h.diameter_spec.1 ha
  unfold htLoss
  grind

theorem toll_nonneg {e : Fin I.m} (he : w.M e = true) : 0 ≤ w.toll e := by
  have := h.vary he
  unfold toll
  grind

theorem unspent_nonneg : 0 ≤ w.unspent := by
  unfold unspent
  rw [I.within_eq]
  apply rs_nonneg
  intro e _
  have h0 := I.within_nonneg h.nonneg w.U e
  by_cases hp : 0 < I.within w.U w.y e
  · exact Rat.mul_nonneg h0 (h.toll_nonneg ((I.within_pos _ _ _).mp hp))
  · have hz : I.within w.U w.y e = 0 := Rat.le_antisymm (by grind) h0
    rw [hz,Rat.zero_mul]; exact Rat.le_refl

theorem min_pair : 2*w.bill w.ref ≤ w.r*w.diam + 2*w.heightBill := by
  rw [← w.bill_pair]
  have := h.ref_spec.2 _ h.diameter_spec.1
  have := h.ref_spec.2 _ h.diameter_spec.2.1
  grind
end Good
end Site
end Instance
end ConstrainedForest
