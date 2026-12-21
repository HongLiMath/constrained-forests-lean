import Posimodular
/-! Height of every terminal. Sum the five split-cut inequalities
directly, so the three exceptional sets of levels need no separate count. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ConstrainedForest
open BSet
theorem threshold_one : 1 ≤ thresholdCF := by
  have hl : ∀ x : Rat, 11000*x ≤ 1 → 1 ≤ 2-x := by intro x h; grind
  exact hl _ lambda_small

theorem height_calc {t r pA pB pC pD pF pH aA aB aC aD aF aH : Rat}
    (ht : 1 ≤ t) (hc : r < t) (h1 : t ≤ pA+aA) (h2 : t ≤ pB+aB)
    (h3 : t ≤ pC+aC) (h4 : t ≤ pD+aD) (h5 : t ≤ pF+aF)
    (hi : pC+pD+pF ≤ pA+pB+pH) (he : aA+aB+aF ≤ r ∧ aC+aD+aH ≤ r) :
    1 ≤ 2*((pA-r/2)+(pB-r/2))+(pH-aH) := by
  have := twice_half r
  grind

namespace Instance.Site
variable {I : Instance} (w : I.Site)

def leftOf (s : Rat) := compl (above w.hor s)
def rightOf (s : Rat) := compl (above w.rev s)

theorem separated {s : Rat} (hs : 2*s < w.diam) : disj (w.leftOf s) (w.rightOf s) := by
  intro v hv
  simp [leftOf,compl,above] at hv
  simp [rightOf,compl,above,rev]
  grind

namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem level_height {v : I.Vertex} (hv : w.P v = true) {s : Rat}
    (hs : 0 ≤ s) (hh : s < w.ht v) :
    1 ≤ 2*(w.horLoss w.hor s+w.horLoss w.rev s) + w.htLoss s := by
  obtain ⟨hl,hz,hbig⟩ := h.terminal_height hv
  have hs' : 2*s < w.diam := by grind
  have hs'' : s < w.diam := by grind
  let A := w.leftOf s
  let B := w.rightOf s
  let H := above w.ht s
  have al : A w.l = true := by simp [A,leftOf,compl,above,h.left_end.1]; grind
  have bz : B w.z = true := by simp [B,rightOf,compl,above,h.right_end.2.2]; grind
  have av : A v = false := by simp [A,leftOf,compl,above]; grind
  have bv : B v = false := by simp [B,rightOf,compl,above]; grind
  have nhl : H w.l = false := by simp [H,above,h.left_end.2.1]; grind
  have nhz : H w.z = false := by simp [H,above,h.right_end.2.1]; grind
  obtain ⟨hpl,hpz,_⟩ := h.diameter_spec
  have ha : w.spans A := ⟨⟨_,hpl,al⟩,_,hv,av⟩
  have hb : w.spans B := ⟨⟨_,hpz,bz⟩,_,hv,bv⟩
  have hca : w.spans (diff A H) :=
    ⟨⟨_,hpl,by simp [diff,al,nhl]⟩,_,hv,by simp [diff,av]⟩
  have hcb : w.spans (diff B H) :=
    ⟨⟨_,hpz,by simp [diff,bz,nhz]⟩,_,hv,by simp [diff,bv]⟩
  have hhv : H v = true := decide_eq_true hh
  have hf : w.spans (I.middle A B H) :=
    ⟨⟨_,hv,by simp [middle,diff,hhv,av,bv]⟩,_,hpl,by simp [middle,diff,nhl]⟩
  have hd : disj A B := w.separated hs'
  have he := height_calc threshold_one h.cut_lt (h.span_bounds ha).1 (h.span_bounds hb).1
    (h.span_bounds hca).1 (h.span_bounds hcb).1 (h.span_bounds hf).1
    (I.middle_cut h.nonneg w.U hd H) (I.middle_ports h.nonneg w.U hd H)
  have eqA : w.p A = w.p (above w.hor s) := I.p_compl _ _ _
  have eqB : w.p B = w.p (above w.rev s) := I.p_compl _ _ _
  rw [eqA,eqB] at he
  unfold horLoss below
  rw [decide_eq_true hs'',ind_true,Rat.one_mul]
  exact he

theorem height {v : I.Vertex} (hv : w.P v = true) : w.ht v ≤ 300*w.slack := by
  let ds := w.samples []
  have hv' := h.samples_ok [] (f:=w.ht) (.inr (.inr rfl)) v
  have he : area ds (below (w.ht v)) = w.ht v := by
    rw [show ds = w.samples [] from rfl,(w.partition []).below_eq _ hv'.1 hv'.2.1 hv'.2.2]
    grind
  have hm : area ds (below (w.ht v)) ≤ area ds (fun s =>
      2*(w.horLoss w.hor s+w.horLoss w.rev s)+w.htLoss s) := by
    apply (w.partition []).mono
    intro d hd
    have hs := Rat.le_of_lt ((w.partition []).valid _ hd).2.1
    by_cases hh : d.x < w.ht v
    · rw [below,decide_eq_true hh,ind_true]
      exact h.level_height hv hs hh
    · rw [below,decide_eq_false hh,ind_false]
      have := h.hor_loss_nonneg (f:=w.hor) (.inl rfl) hs
      have := h.hor_loss_nonneg (f:=w.rev) (.inr rfl) hs
      have := h.ht_loss_nonneg hs
      grind
  rw [he,area_add,area_smul,area_add] at hm
  unfold ds at hm
  have := h.loss_bounds [] (f:=w.hor) (.inl rfl)
  have := h.loss_bounds [] (f:=w.rev) (.inr rfl)
  grind

end Good
end Instance.Site
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Good.height
