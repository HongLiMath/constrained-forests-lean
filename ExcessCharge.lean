import OwnedMass
/-! A cumulative price function pays for the excess both when a
block is born and at its parent. This uses only strict initial levels. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet Kruskal Off
variable {n : Nat} {P B : Mask n} {u : Table n} {L : Book n} {q : Branch n}
    {G : Near.Graph n} {f : Rat → Rat}

theorem span_nn (hu : Nonneg P u) (hs : sub B P) (hb : Live B) : 0 ≤ span B u := by
  obtain ⟨a,b,ha,hb,he⟩ := (span_spec u hb).1
  rw [← he]
  exact hu _ _ (hs _ ha) (hs _ hb)

theorem Exact.below_span (h : Exact u q) (hl : q.Legal) {A : Mask n} (ha : A ∈ q.kids) :
    span A u < q.p := by
  obtain ⟨x,y,hx,hy,he⟩ := (span_spec u (hl.live A ha)).1
  rw [← he]
  exact h.strict _ ha x y hx hy

theorem children_bill (hg : Near.Suitable P G) (hu : Nonneg P u)
    (hs : sub q.top P) (hl : q.Legal) (hr : Exact u q)
    (hj : ∀ t, 0 ≤ t → t < q.p → f t + 2*q.p ≤ f q.p) :
    rs q.kids (fun A => (f (span A u)+span A u)*excess G A) ≤ (f q.p-q.p)*income G q := by
  rw [income,← rs_smul]
  apply rs_mono
  intro A ha
  have hA := sub_trans (hl.below _ ha) hs
  have hh := hr.below_span hl ha
  have h1 := hj _ (span_nn hu hA (hl.live A ha)) hh
  exact Rat.mul_le_mul_of_nonneg_right (by grind) (excess_nn hg hA (hl.live A ha))

theorem node_charge {a b p s t z : Rat} (he : z ≤ (a-p)*s) (hb : b=p) :
    p*(s+t) - a*(s-t) + z ≤ (a+b)*t := by subst b; grind

theorem excess_charge (h : Initial u P L) (hg : Near.Suitable P G)
    (hu : Nonneg P u) (hd : ∀ x, u x x = 0) (hf : f 0 = 0)
    (hj : ∀ q ∈ L, ∀ t, 0 ≤ t → t < q.p → f t + 2*q.p ≤ f q.p) :
    rs L (cost G) ≤ 2*(quote G u f - rs L (fun q => q.tax f)) +
      (f (span P u)+span P u)*excess G P := by
  let F := fun A => (f (span A u)+span A u)*excess G A
  have hh := initial_history h
  have h1 : rs L (fun q => cost G q-f q.p*(income G q-excess G q.top)) ≤ F P := by
    refine h.descend ?_ ?_
    · intro A _ ha ht
      obtain ⟨x,y,hx,hy,he⟩ := (span_spec u ha).1
      unfold F
      rw [← he,ht x y hx hy,hf,Rat.zero_add,Rat.zero_mul]
      exact Rat.le_refl
    · intro q hq
      obtain ⟨hs,hl,hr⟩ := h.member q hq
      have hw := width hh hq
      have hw' : f (span q.top u) = f q.p := congrArg f hw.symm
      dsimp only [F,cost]
      rw [hw']
      exact node_charge (children_bill hg hu hs hl hr (hj q hq)) hw.symm
  rw [rs_sub,account hh hg hd hf] at h1
  exact (show ∀ a b c : Rat, a-b ≤ c → a ≤ b+c by intros; grind) _ _ _ h1

theorem excess_component (h : History u P L) (hg : Near.Suitable P G) (hq : q ∈ L) :
    0 ≤ q.p*income G q ∧ 0 ≤ q.p*excess G q.top ∧
      q.p*income G q ≤ cost G q ∧ q.p*excess G q.top ≤ cost G q := by
  obtain ⟨hs,hl,hr⟩ := h.member _ hq
  have ha := Rat.mul_nonneg (Rat.le_of_lt hr.pos) (income_nn hg hs hl)
  have hb := Rat.mul_nonneg (Rat.le_of_lt hr.pos) (excess_nn hg hs hl.nonempty)
  unfold cost
  grind
end ConstrainedForest.Strata
