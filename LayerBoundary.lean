import DyadicLayer
/-! A separated pair is paid by one of two adjacent dyadic boundaries
of the larger radius. Their mean charge is at most six edge lengths. -/
set_option autoImplicit false
namespace ConstrainedForest.Layers

def cutsAt (x y : Rat) (i : Int) := [x/twoZ i,y/twoZ i]
def endpoints (x y : Rat) := cutsAt x y (decade y) ++ cutsAt x y (decade y-1)
def event (x y : Rat) (i : Int) (b : Rat) :=
  y*ind (over (x/twoZ i) (y/twoZ i) b)
def crossFee (x y b : Rat) := event x y (decade y) b + event x y (decade y-1) b

variable {b x y l k : Rat} {i : Int} {xs : List Rat} {ds : Mesh}

theorem event_nn (x : Rat) (i : Int) (b : Rat) (hy : 0 ≤ y) :
    0 ≤ event x y i b := Rat.mul_nonneg hy (ind_nonneg _)
theorem cross_nn (b : Rat) (x : Rat) (hy : 0 ≤ y) : 0 ≤ crossFee x y b :=
  Rat.add_nonneg (event_nn _ _ _ hy) (event_nn _ _ _ hy)
theorem event_eq (hx : x ≤ unitAt b i) (hy : unitAt b i < y) : event x y i b = y := by
  have hl : ¬ b < x/twoZ i :=
    fun h => Rat.not_lt.mpr hx ((Rat.lt_div_iff (twoZ_pos _)).mp h)
  have hr : b < y/twoZ i := (Rat.lt_div_iff (twoZ_pos _)).mpr hy
  simp [event,over,hl,hr]
theorem separated_fee (hb : 1 ≤ b) (hc : b < 2) (hx : 0 ≤ x) (he : x ≤ y)
    (hd : layer b x ≠ layer b y) : y ≤ crossFee x y b := by
  obtain ⟨hl,hr⟩ := separates hb hc hx he hd
  have hy := le_lt (Rat.le_trans hx hl) hr
  rw [layer,if_pos hy,indexAt] at hl hr
  unfold crossFee
  split at hl <;> rename_i h
  · rw [if_pos h] at hr
    rw [event_eq hl hr]
    exact Rat.le_trans (show y ≤ y+0 by rw [Rat.add_zero]; exact Rat.le_refl)
      (price_add Rat.le_refl (event_nn _ _ _ (Rat.le_of_lt hy)))
  · rw [if_neg h] at hr
    have hh := event_nn x (decade y) b (Rat.le_of_lt hy)
    rw [event_eq hl hr]
    exact Rat.le_trans (show y ≤ 0+y by rw [Rat.zero_add]; exact Rat.le_refl)
      (price_add hh Rat.le_refl)

theorem event_mean (hm : Part 1 2 xs ds) (hl : x/twoZ i ∈ xs) (hr : y/twoZ i ∈ xs)
    (hn : 0 ≤ y) (hxy : x ≤ y) (he : y ≤ l+x) (hk : 0 ≤ k) (hy : y ≤ k*twoZ i) :
    area ds (event x y i) ≤ k*l := by
  have hz := twoZ_pos i
  have ha : x/twoZ i ≤ y/twoZ i := by
    apply Rat.le_of_mul_le_mul_right _ hz
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hz),Rat.div_mul_cancel (Rat.ne_of_gt hz)]
    exact hxy
  have hh := clip_step (by decide +kernel : (1:Rat)≤2) ha
  have ht : twoZ i*(y/twoZ i - x/twoZ i) ≤ l := by
    have := Rat.div_mul_cancel (a:=y) (Rat.ne_of_gt hz)
    have := Rat.div_mul_cancel (a:=x) (Rat.ne_of_gt hz)
    grind
  unfold event
  rw [area_smul,hm.band_measure (by decide +kernel) hl hr,variationBand,gap,if_pos hh.1]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hh.2 hn)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hy (show 0 ≤ y/twoZ i - x/twoZ i by grind))
  rw [Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left ht hk

theorem cross_mean (hm : Part 1 2 xs ds) (hv : ∀ z ∈ endpoints x y, z ∈ xs)
    (hn : 0 ≤ y) (hxy : x ≤ y) (he : y ≤ l+x) : area ds (crossFee x y) ≤ 6*l := by
  have ha : y ≤ 2*twoZ (decade y) := by
    by_cases hy : 0 < y
    · exact Rat.le_of_lt (decade_bounds hy).2
    have := twoZ_pos (decade y); grind
  have hb : y ≤ 4*twoZ (decade y-1) := by
    have hz := twoZ_succ (decade y-1)
    rw [Int.sub_add_cancel] at hz
    grind
  have m := fun z (h : z ∈ cutsAt x y (decade y)) => hv _ (List.mem_append_left _ h)
  have n := fun z (h : z ∈ cutsAt x y (decade y-1)) => hv _ (List.mem_append_right _ h)
  unfold crossFee
  rw [area_add,show 6*l=2*l+4*l by grind]
  exact price_add
    (event_mean hm (m _ List.mem_cons_self) (m _ (List.mem_cons_of_mem _ List.mem_cons_self))
      hn hxy he (by decide +kernel) ha)
    (event_mean hm (n _ List.mem_cons_self) (n _ (List.mem_cons_of_mem _ List.mem_cons_self))
      hn hxy he (by decide +kernel) hb)
end ConstrainedForest.Layers
