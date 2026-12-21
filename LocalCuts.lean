import SelectRegion
/-! Accounting for a cut in U and its relative complement. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def pCut (U : I.Cut) (y : I.Point) (X : I.Cut) : Rat :=
  rs (List.finRange I.m) (fun e => if I.inner U e then y e*ind (I.cutBit X e) else 0)

def aCut (U : I.Cut) (y : I.Point) (X : I.Cut) : Rat :=
  I.boundary U y (fun e => ind (X (I.port U e)))

theorem p_nonneg {y : I.Point} (hy : ∀ e, 0 ≤ y e) (U X : I.Cut) :
    0 ≤ I.pCut U y X := by
  apply rs_nonneg
  intro e _
  split
  · exact Rat.mul_nonneg (hy _) (ind_nonneg _)
  · exact Rat.le_refl

theorem a_nonneg {y : I.Point} (hy : ∀ e, 0 ≤ y e) (U X : I.Cut) :
    0 ≤ I.aCut U y X :=
  I.boundary_nonneg (fun _ _ => ind_nonneg _) hy

theorem a_le {y : I.Point} (hy : ∀ e, 0 ≤ y e) (U X : I.Cut) :
    I.aCut U y X ≤ I.capY y U := by
  rw [I.capY_boundary]
  apply rs_mono_fin
  intro e
  apply Rat.mul_le_mul_of_nonneg_right _ (hy e)
  unfold chargeOn
  split
  · exact ind_le _
  · exact Rat.le_refl

theorem cut_partition (y : I.Point) (U X : I.Cut) :
    I.capY y (cap U X) = I.pCut U y X + I.aCut U y X := by
  rw [I.capY_sum]
  unfold pCut aCut boundary
  rw [← rs_add]
  apply rs_congr
  intro e _
  unfold chargeOn cutBit inner cap port
  cases h1 : U (I.left e) <;> cases h2 : U (I.right e) <;>
    cases h3 : X (I.left e) <;> cases h4 : X (I.right e) <;> simp_all

theorem other_partition (y : I.Point) (U X : I.Cut) :
    I.capY y (diff U X) = I.pCut U y X + I.capY y U - I.aCut U y X := by
  rw [capY_sum,capY_sum]
  unfold pCut aCut boundary
  rw [← rs_add,← rs_sub]
  apply rs_congr
  intro e _
  unfold chargeOn cutBit inner diff port
  cases h1 : U (I.left e) <;> cases h2 : U (I.right e) <;>
    cases h3 : X (I.left e) <;> cases h4 : X (I.right e) <;> simp_all <;> grind

theorem cap_trace_sub (U X : I.Cut) :
    sub (I.terminalsIn (cap U X)) (I.terminalsIn U) := by
  intro v hv
  simp [cap] at hv ⊢
  exact ⟨hv.1.1,hv.2⟩

theorem cut_compare {y : I.Point} {t : Rat} {U : I.Cut} (h : I.MinimumRegion y t U)
    {V : I.Cut} (hl : I.live V) (hsub : sub (I.terminalsIn V) (I.terminalsIn U)) :
    I.capY y U ≤ I.capY y V := by
  by_cases same : I.terminalsIn V = I.terminalsIn U
  · exact h.minimum V same
  · have miss : ∃ b, I.terminalsIn U b = true ∧ I.terminalsIn V b = false := by
      apply Classical.byContradiction
      intro no
      apply same
      apply BSet.ext
      intro v
      refine ⟨hsub v,?_⟩
      intro hv
      cases hv' : I.terminalsIn V v with
      | false => exact False.elim (no ⟨v,hv,hv'⟩)
      | true => rfl
    have := h.irreducible V ⟨hl,hsub,miss⟩
    have := h.small
    grind

/-- Domination for every level set that misses a terminal. -/
theorem p_dominates {y : I.Point} {t : Rat} {U : I.Cut} (h : I.MinimumRegion y t U)
    {X : I.Cut} {a : I.Vertex} (ha : I.terminalsIn U a = true) (hx : X a = false) :
    I.aCut U y X ≤ I.pCut U y X := by
  have hl : I.live (diff U X) := by
    obtain ⟨hu,ht⟩ := (I.trace_in U a).mp ha
    exact ⟨a,by simp [hu,ht,hx,diff]⟩
  have hh := I.cut_compare h hl (I.cap_trace_sub U (compl X))
  rw [I.other_partition] at hh
  grind

/-- Both inequalities in (split), without a connectedness hypothesis on X. -/
theorem split_bounds {y : I.Point} {t : Rat} {U : I.Cut} (h : I.MinimumRegion y t U)
    {X : I.Cut} {a b : I.Vertex} (ha : I.terminalsIn U a = true)
    (hb : I.terminalsIn U b = true) (hx : X a = true) (hx' : X b = false) :
    t ≤ I.pCut U y X+I.aCut U y X ∧
    t ≤ I.pCut U y X+I.capY y U-I.aCut U y X := by
  obtain ⟨hua,hta⟩ := (I.trace_in U a).mp ha
  obtain ⟨hub,htb⟩ := (I.trace_in U b).mp hb
  rw [← I.cut_partition,← I.other_partition]
  exact ⟨h.irreducible _ ⟨⟨a,by simp [cap,hua,hta,hx]⟩,I.cap_trace_sub U X,
      b,hb,by simp [terminalsIn,cap,hx']⟩,
    h.irreducible _ ⟨⟨b,by simp [diff,hub,htb,hx']⟩,I.cap_trace_sub U (compl X),
      a,ha,by simp [terminalsIn,cap,diff,hx]⟩⟩

theorem restricted_connected {y : I.Point} {t : Rat} {R : I.Region}
    (h : I.Chosen y t R) : (I.restricted R.U h.zero).feasible (I.internalEdges R.U y) := by
  rw [I.restricted_feasible]
  intro S hm
  have hs := (I.components_spec _ _).mpr hm
  have hmono : ∀ v, R.U v = true → S R.a = S v := by
    intro v hv
    apply hs
    change I.keepAt R.U y R.a v = true
    rw [h.connected,hv]
  cases ha : S R.a with
  | true =>
    have he : cap R.U S = R.U := by
      funext v
      cases hu : R.U v with
      | false => simp [cap,hu]
      | true => simp [cap,hu,← hmono v hu,ha]
    rw [he,h.zero]
  | false =>
    have he : cap R.U S = nil := by
      funext v
      cases hu : R.U v with
      | false => simp [cap,hu,nil]
      | true => simp [cap,hu,← hmono v hu,ha,nil]
    rw [he,I.proper.empty]
end ConstrainedForest.Instance
