import TraceSearch
/-! Finishing the choice of the region. The first minimum cut call after
the trace loop fixes all terminals. The second operation keeps only the
component of a terminal in the positive internal support. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def inPins (U : I.Cut) := I.terminalsIn U
def outPins (U : I.Cut) := I.terminalsIn (compl U)

theorem pins_trace (U V : I.Cut) :
    I.pins (I.inPins U) (I.outPins U) V ↔ I.terminalsIn V = I.terminalsIn U := by
  constructor
  · rintro ⟨h₁,h₂⟩
    apply BSet.ext
    intro v
    have h := h₁ v
    have k := h₂ v
    simp only [inPins,outPins,trace_in,compl,Bool.not_eq_true'] at h k ⊢
    cases hv : U v <;> grind
  · intro he
    have h : ∀ v, I.terminalsIn V v = true ↔ I.terminalsIn U v = true := by
      intro v; rw [he]
    constructor
    · intro v hv
      exact ((I.trace_in V v).mp ((h v).mpr hv)).1
    · intro v hv
      have k := h v
      simp only [outPins,trace_in,compl,Bool.not_eq_true'] at hv k
      cases hx : V v <;> grind

def minimize (cut : I.PinCut) (U : I.Cut) : I.Cut :=
  cut (I.inPins U) (I.outPins U)

theorem minimize_spec {cut : I.PinCut} {y : I.Point} (hm : I.MinPins y cut)
    (U : I.Cut) : I.terminalsIn (I.minimize cut U) = I.terminalsIn U ∧
      ∀ V, I.terminalsIn V = I.terminalsIn U → I.capY y (I.minimize cut U) ≤ I.capY y V := by
  constructor
  · exact (I.pins_trace U _).mp (hm _ _ _ ((I.pins_trace U U).mpr rfl)).1
  · exact fun V h => (hm _ _ V ((I.pins_trace U V).mpr h)).2

structure MinimumRegion (y : I.Point) (t : Rat) (U : I.Cut) : Prop extends I.SmallTrace y t U where
  minimum : ∀ V, I.terminalsIn V = I.terminalsIn U → I.capY y U ≤ I.capY y V

theorem refine_trace {U V : I.Cut} {y : I.Point} {t : Rat} (h : I.SmallTrace y t U)
    (same : I.terminalsIn V = I.terminalsIn U)
    (lo : ∀ X, I.terminalsIn X = I.terminalsIn U → I.capY y V ≤ I.capY y X) :
    I.MinimumRegion y t V := by
  have vLive : I.live V := by unfold live; rw [same]; exact h.live
  have vSmall : I.capY y V < t := by
    have := lo U rfl
    have := h.small
    grind
  refine ⟨⟨vLive,vSmall,?_⟩,?_⟩
  · intro X hx
    apply h.irreducible X
    unfold shrink at hx ⊢
    rw [same] at hx
    exact hx
  · intro X hx
    exact lo X (hx.trans same)

def initialRegion (y : I.Point) (t : Rat) (cut : I.PinCut) :=
  I.minimize cut (I.shrinkLoop y t cut (I.n+1) all)

theorem live_all (h : ¬I.feasible nil) : I.live all := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply I.empty_feasible
  intro v
  cases hv : Proper.terminal I.f v with
  | false => rfl
  | true => exact False.elim (hn ⟨v,(I.trace_in all v).mpr ⟨rfl,hv⟩⟩)

theorem initialRegion_spec {cut : I.PinCut} {y : I.Point} {t : Rat} (ht : 0 < t)
    (hm : I.MinPins y cut) (hn : ¬I.feasible nil) :
    I.MinimumRegion y t (I.initialRegion y t cut) := by
  have hk : card (I.terminalsIn all) < I.n+1 := by
    apply Nat.lt_succ_of_le
    unfold card
    apply Nat.le_trans (List.length_filter_le _ _)
    rw [List.length_finRange]; exact Nat.le_refl _
  have hh := I.loop_spec hm _ all (I.live_all hn) (by rw [I.capY_full]; exact ht) hk
  exact I.refine_trace hh (I.minimize_spec hm _).1 (I.minimize_spec hm _).2

theorem zero_small {y : I.Point} {t : Rat} {U : I.Cut}
    (hc : I.Covers y) (ht : t ≤ 2) (h : I.SmallTrace y t U) : I.f U = false := by
  cases hz : I.f U with
  | false => rfl
  | true =>
    have := hc U hz
    have := h.small
    grind

theorem live_pair {U : I.Cut} {a : I.Vertex}
    (hz : I.f U = false) (ha : I.terminalsIn U a = true) :
    ∃ b, a ≠ b ∧ I.terminalsIn U b = true := by
  apply Classical.byContradiction
  intro no
  have he : I.terminalsIn U = Proper.singleton a := by
    apply BSet.ext
    intro b
    simp only [Proper.singleton,beq_iff_eq]
    constructor
    · intro hb
      by_cases h : a = b
      · exact h.symm
      · exact False.elim (no ⟨b,h,hb⟩)
    · intro h; subst b; exact ha
  have ht := I.proper.trace U
  change I.f (I.terminalsIn U) = I.f U at ht
  rw [he,hz] at ht
  have ht' := ((I.trace_in U a).mp ha).2
  change I.f (Proper.singleton a) = true at ht'
  grind

def internalEdges (U : I.Cut) (y : I.Point) : I.Edges := cap (I.inner U) (I.support y)
def keepAt (U : I.Cut) (y : I.Point) (v : I.Vertex) :=
  (I.components (I.internalEdges U y)).cell v

theorem keep_subset {U : I.Cut} {v : I.Vertex} (hv : U v = true)
    (y : I.Point) : sub (I.keepAt U y v) U := by
  have hm : I.misses (I.internalEdges U y) U := by
    intro e he
    simp [internalEdges,cap,inner] at he
    rw [he.1.1,he.1.2]
  exact (I.components _).sub_of_stable ((I.components_spec _ _).mpr hm) hv

theorem keep_cheaper {U : I.Cut} {v : I.Vertex} {y : I.Point}
    (hy : ∀ e, 0 ≤ y e) (hv : U v = true) : I.capY y (I.keepAt U y v) ≤ I.capY y U := by
  rw [I.capY_sum,I.capY_sum]
  apply rs_mono_fin
  intro e
  have h0 := hy e
  by_cases h : 0 < y e
  · apply Rat.mul_le_mul_of_nonneg_left _ h0
    apply ind_mono
    rw [cutBit_iff,cutBit_iff]
    intro hx
    have hsub := I.keep_subset hv y
    intro he
    cases hu : U (I.left e) with
    | false =>
      have hw := hsub (I.left e)
      have ht := hsub (I.right e)
      unfold crosses at hx
      cases h₁ : I.keepAt U y v (I.left e) <;>
        cases h₂ : I.keepAt U y v (I.right e) <;> grind
    | true =>
      have hr : U (I.right e) = true := he.symm.trans hu
      have hi : I.internalEdges U y e = true := by simp [internalEdges,inner,cap,support,hu,hr,h]
      have hm := (I.components_spec (I.internalEdges U y) _).mp
        ((I.components _).stable_cell v)
      exact hx (hm e hi)
  · have hz : y e = 0 := by grind
    rw [hz,Rat.zero_mul,Rat.zero_mul]
    exact Rat.le_refl

theorem keep_exact {U : I.Cut} {v : I.Vertex} {y : I.Point} {t : Rat}
    (hy : ∀ e, 0 ≤ y e) (h : I.MinimumRegion y t U) (hv : I.terminalsIn U v = true) :
    I.MinimumRegion y t (I.keepAt U y v) ∧
    I.terminalsIn (I.keepAt U y v) = I.terminalsIn U := by
  let W := I.keepAt U y v
  obtain ⟨hv₁,hv₂⟩ := (I.trace_in U v).mp hv
  have hw : W v = true := (I.components _).refl _
  have hsub := I.keep_subset hv₁ y
  have hcost := I.keep_cheaper hy hv₁
  have htrace : sub (I.terminalsIn W) (I.terminalsIn U) := by
    intro x hx
    obtain ⟨hx,ht⟩ := (I.trace_in W x).mp hx
    exact (I.trace_in U x).mpr ⟨hsub x hx,ht⟩
  have ht : I.terminalsIn W = I.terminalsIn U := by
    apply BSet.ext
    intro x
    refine ⟨htrace x,?_⟩
    intro hx
    cases hs : I.terminalsIn W x with
    | true => rfl
    | false =>
      have hlive : I.live W := ⟨v,(I.trace_in W v).mpr ⟨hw,hv₂⟩⟩
      have hbad := h.irreducible W ⟨hlive,htrace,x,hx,hs⟩
      have := h.small
      change I.capY y W ≤ I.capY y U at hcost
      grind
  exact ⟨I.refine_trace h.toSmallTrace ht
    (fun X hx => Rat.le_trans hcost (h.minimum X hx)),ht⟩
end ConstrainedForest.Instance
