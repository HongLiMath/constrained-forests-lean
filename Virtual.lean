import Tether
/-! The counting-only virtual link. Degree ignores all vertices
outside the terminals after completion of the split. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Off
variable {I : Instance} (H : I.TrailSystem)
def extra := posPart (2-H.r₀)
def augmented (a : I.Vertex) (X : I.Cut) := H.degree X + ind (X a)*H.extra

theorem extra_nonneg : 0 ≤ H.extra := (posPart_bounds _).1
theorem augmented_full : 2 ≤ H.r₀ + H.extra := by
  exact (show ∀ r : Rat, 2 ≤ r+posPart (2-r) by
    intro r; have := (posPart_bounds (2-r)).2; grind) _

theorem degree_agree (hc : Complete H.G (marked H.P)) {X Y : I.Cut}
    (h : ∀ u, H.P u = true → X u = Y u) : H.degree X = H.degree Y := by
  have he : ∀ u, marked H.P u = true → up X u = up Y u := by
    rintro (_|u) hm
    · rfl
    · exact h u hm
  unfold degree Off.size
  apply congrArg (fun z => I.copySize*z)
  apply rs_congr
  intro p hp
  by_cases hd : p.src = p.dst
  · simp [Wire.hit,hd]
  · obtain ⟨ha,hb⟩ := hc _ hp hd
    rw [Wire.hit,Wire.hit,he _ ha,he _ hb]

theorem aug_lower (hk : H.Protected) {a : I.Vertex} (ha : H.P a = true)
    {X : I.Cut} (hx : ∃ u, H.P u = true ∧ X u = true) : 2 ≤ H.augmented a X := by
  unfold augmented
  by_cases hy : ∃ u, H.P u = true ∧ X u = false
  · exact (show ∀ x y : Rat, 2 ≤ x → 0 ≤ y → 2 ≤ x+y by intros; grind) _ _
      (hk.lower X ⟨hx,hy⟩) (Rat.mul_nonneg (ind_nonneg (X a)) H.extra_nonneg)
  · have hs : ∀ u, H.P u = true → X u = true := by
      intro u hu
      cases he : X u with
      | true => rfl
      | false => exact False.elim (hy ⟨u,hu,he⟩)
    rw [H.degree_agree hk.complete (Y:=all) hs,hs a ha,ind_true,Rat.one_mul]
    exact H.augmented_full

theorem all_cuts (hk : H.Protected) {a : I.Vertex} (ha : H.P a = true)
    {X : BSet (Node I.n)} {u v : Node I.n} (hu : marked H.P u = true)
    (hv : marked H.P v = true) (hne : X u ≠ X v) :
    2 ≤ I.copySize * Off.size H.G X + ind (X (some a) != X none)*H.extra := by
  have h1 : ∀ x, marked H.P x = true → X x ≠ X none →
      ∃ i, H.P i = true ∧ fromOutside X i = true := by
    rintro (_|i) hi hx
    · contradiction
    · exact ⟨i,hi,by simp [fromOutside,hx]⟩
  have hh := H.aug_lower hk ha (X:=fromOutside X) (by
    by_cases hu' : X u = X none
    · exact h1 _ hv (by grind)
    · exact h1 _ hu hu')
  have he : ∀ x, up (fromOutside X) x = (X x != X none) := by
    rintro (_|i) <;> simp [up,fromOutside]
  have hs : Off.size H.G (up (fromOutside X)) = Off.size H.G X := by
    apply rs_congr
    intro p _
    rw [Wire.hit,Wire.hit,he,he,negate_both]
  unfold augmented degree at hh
  rw [hs] at hh
  exact hh
end ConstrainedForest.Instance.TrailSystem
