import Stock
/-! Residual cost retained inside strips. Only bad horizontal levels and
the short interval below the chosen height can charge the baseline terms. -/
set_option autoImplicit false
namespace ConstrainedForest

def exceeds (l : Rat) (f : Rat → Rat) (s : Rat) := ind (decide (l < f s))
theorem Part.exceeds_length {a b l K : Rat} {xs : List Rat} {ds : Mesh} {f : Rat → Rat}
    (h : Part a b xs ds) (hf : ∀ d ∈ ds, 0 ≤ f d.x) (hl : 0 < l) (hc : area ds f ≤ l*K) :
    area ds (exceeds l f) ≤ K := by
  apply Rat.le_of_mul_le_mul_left _ hl
  rw [← area_smul]
  apply Rat.le_trans _ hc
  apply h.mono
  intro d hd
  unfold exceeds
  by_cases he : l < f d.x
  · rw [decide_eq_true he,ind_true,Rat.mul_one]
    exact Rat.le_of_lt he
  · rw [decide_eq_false he,ind_false,Rat.mul_zero]
    exact hf d hd

theorem hor_budget_calc {r D s a b l : Rat} (hb : b = a-below D s*(r/2))
    (h1 : 0 ≤ b) (h2 : 0 ≤ r) (x : Rat) (hx : x ≤ a)
    (h0 : s < D → b ≤ l → x = 0) :
    x ≤ b+ind (decide (l < b))*(r/2) := by
  have := twice_half r
  by_cases hc : l < b
  · rw [decide_eq_true hc,ind_true,Rat.one_mul]
    by_cases hd : s < D <;> simp [below,hd] at hb <;> grind
  · rw [decide_eq_false hc,ind_false,Rat.zero_mul]
    by_cases hd : s < D
    · rw [h0 hd (Rat.not_lt.mp hc)]; grind
    · simp [below,hd] at hb; grind

theorem width_arithmetic {x y z p q t S B K r l : Rat} (hr : r < 2-l) (hl : 0 < l)
    (hr0 : 0 ≤ r) (hb : B ≤ K) (hk : 0 < K) (hs : S ≤ K)
    (h1 : x ≤ p+B*(r/2)) (h2 : y ≤ q+K*r) (h3 : z ≤ t) (h4 : p+q+t ≤ S) :
    z+(x+y) ≤ 10*K := by
  have hr2 : r/2 ≤ 1 := by have := twice_half r; grind
  have h0 : 0 ≤ r/2 := by have := twice_half r; grind
  have := Rat.mul_le_mul_of_nonneg_right hb h0
  have := Rat.mul_le_mul_of_nonneg_left hr2 (Rat.le_of_lt hk)
  have := Rat.mul_le_mul_of_nonneg_left (show r ≤ 2 by grind) (Rat.le_of_lt hk)
  grind

namespace Instance.Site
variable {I : Instance} (w : I.Site)
def badLength := area w.grid (exceeds lambdaCF (w.horLoss w.hor))
def horizontal (s : Rat) := I.pCut w.U w.stock (above w.hor s)
def vertical (s : Rat) := I.pCut w.U w.stock (above w.ht s)

namespace Narrow
variable {w : I.Site} (h : w.Narrow)
include h
theorem bad_length : w.badLength ≤ w.allowance := by
  have hx : area w.grid (w.horLoss w.hor) ≤ w.slack :=
    (h.toGood.loss_bounds w.offsets (f:=w.hor) (.inl rfl)).2.1
  exact w.grid_part.exceeds_length
    (fun _ hd => h.toGood.hor_loss_nonneg (.inl rfl) (Rat.le_of_lt (w.grid_part.valid _ hd).2.1))
    lambda_pos (Rat.le_trans hx (Rat.le_of_lt h.bounds.2.2.1))

theorem horizontal_bound :
    area w.grid w.horizontal ≤ area w.grid (w.horLoss w.hor) + w.badLength*(w.r/2) := by
  unfold badLength
  rw [← area_mul,← area_add]
  apply w.grid_part.mono
  intro d hd
  have hs := Rat.le_of_lt (w.grid_part.valid _ hd).2.1
  exact hor_budget_calc (a:=w.p (above w.hor d.x)) (D:=w.diam) (s:=d.x)
    rfl (h.toGood.hor_loss_nonneg (.inl rfl) hs) h.toGood.cut_nonneg _
    (I.p_le_capacity h.toGood.stock_le _ _) (fun hd' hc =>
      w.quiet_horizontal (w.cut_spec.mpr ⟨hd,hd',hc⟩))

theorem vertical_bound :
    area w.grid w.vertical ≤ area w.grid w.htLoss + w.allowance*w.r := by
  have hA : area w.grid (below w.allowance) = w.allowance := by
    rw [w.grid_part.below_eq _ w.allowance_in (Rat.le_of_lt h.budget) (w.le_ceil _ w.allowance_in)]
    grind
  have hr : area w.grid (fun s => w.htLoss s + below w.allowance s*w.r) =
      area w.grid w.htLoss + w.allowance*w.r := by rw [area_add,area_mul,hA]
  rw [← hr]
  apply w.grid_part.mono
  intro d hd
  have hs := Rat.le_of_lt (w.grid_part.valid _ hd).2.1
  by_cases hd' : d.x < w.allowance
  · rw [below,decide_eq_true hd',ind_true,Rat.one_mul]
    have hx : w.aPort (above w.ht d.x) ≤ w.r := by
      rw [r,← I.capY_boundary]
      exact I.a_le h.toGood.nonneg _ _
    have ht : w.vertical d.x ≤ w.p (above w.ht d.x) := I.p_le_capacity h.toGood.stock_le _ _
    unfold htLoss
    grind
  · rw [vertical,h.quiet_height (Rat.not_lt.mp hd'),below,decide_eq_false hd',ind_false,
        Rat.zero_mul,Rat.add_zero]
    exact h.toGood.ht_loss_nonneg hs

theorem width_eq : w.totalResidual = I.insideSum w.U w.stock w.toll +
    (area w.grid w.horizontal + area w.grid w.vertical) := by
  have ha := I.coarea_p w.grid_part w.U w.stock w.hor
    (h.toGood.samples_ok w.offsets (.inl rfl))
  have hb := I.coarea_p w.grid_part w.U w.stock w.ht
    (h.toGood.samples_ok w.offsets (.inr (.inr rfl)))
  unfold horizontal vertical toll totalResidual
  rw [ha,hb,I.in_sub,I.in_add]
  grind

theorem residual_bound : rs (List.finRange I.n) w.Rcost ≤ 10*w.allowance := by
  rw [w.residual_total,h.width_eq]
  exact width_arithmetic h.toGood.cut_lt lambda_pos h.toGood.cut_nonneg h.bad_length
    h.budget h.bounds.1 h.horizontal_bound h.vertical_bound h.toGood.toll_le
    (h.toGood.coarea w.offsets (.inl rfl))
end Narrow
end Instance.Site
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Narrow.residual_bound
