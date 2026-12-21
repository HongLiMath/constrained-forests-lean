import Sample
/-! Closed core neighborhoods of different groups are disjoint.
A candidate of a different group can enter only in a short end portion. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal

theorem bands_calc {D E z w p q A B g a t : Rat} (hD : 0 < D)
    (h1 : 5*z ≤ D) (h2 : 5*w ≤ D) (h3 : 4096*a*p ≤ D) (h4 : 4096*g*p ≤ D)
    (h5 : 4096*g*q ≤ D) (h6 : A ≤ g*p) (h7 : B ≤ g*q)
    (ht : t = (if p = q then 6*a else g)*(p+q)) (hd : D ≤ z+E)
    (he : E ≤ z+w+A+B+t) : False := by
  subst t
  split at he
  next h => subst q; grind
  next => grind

theorem foreign_calc {D z p q A B g a t : Rat} (hD : 0 < D)
    (hz : 5*z ≤ D) (h3 : 4096*a*p ≤ D) (h4 : 4096*g*p ≤ D)
    (h6 : A ≤ g*p) (h7 : B ≤ g*q) (ht : t = (if q = p then 6*a else g)*(q+p))
    (he : D ≤ 2*z+B+A+t) : q ≠ p ∧ D ≤ 4*g*q := by
  subst t
  split at he
  next h => subst q; grind
  next h => exact ⟨h,by grind⟩

namespace Instance.TrailSystem.BandHit
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {A B : Spot I.n}
    {f : I.Vertex → Rat} {p r z w : Rat}
    (h : H.BandHit d f A p z) (k : H.BandHit d f B r w) (hn : Nonneg H.P d)
include h k hn
theorem ordered (hle : B.p H.P d ≤ A.p H.P d) : H.together d A B := by
  apply Classical.byContradiction
  intro hd
  have he := H.near_ordered hn k.candidate.profile h.candidate.arms k.candidate.arms
    (h.nearby.symm.chain k.nearby) h.candidate.positive hle hd
  exact bands_calc h.height h.reach k.reach h.alpha_small
    h.gamma_small' k.gamma_small' h.candidate.saving k.candidate.saving
    (show H.tolerance d (A.p H.P d) (B.p H.P d) = _ from rfl)
    (h.nearby.shift ⟨_,h.candidate.arms.left⟩) he

theorem disjoint : H.together d A B := by
  by_cases he : B.p H.P d ≤ A.p H.P d
  · exact h.ordered k hn he
  · exact (H.fine_ultra d hn).same_symm k.candidate.arms.left k.candidate.arms.right
      h.candidate.arms.left h.candidate.arms.right (k.ordered h hn (Rat.le_of_lt (Rat.not_le.mp he)))
omit k in
theorem foreign (hk : B.Short H.P d) (hf : B.f = f)
    (hd : ¬H.together d B A) :
    B.p H.P d ≠ A.p H.P d ∧ depth H.P f ≤ 4*gammaCF*B.p H.P d ∧
      least B.l B.r ≤ 5*gammaCF*B.p H.P d := by
  subst f
  have hh := H.proximity hn hk.profile h.candidate.profile hk.arms h.candidate.arms
    h.nearby h.nonnegative hk.positive hd
  have ht : H.tolerance d (B.p H.P d) (A.p H.P d) =
      (if B.p H.P d = A.p H.P d then 6*H.alpha d (A.p H.P d) else gammaCF) *
      (B.p H.P d+A.p H.P d) := by
    unfold tolerance
    split
    next he => rw [he]
    rfl
  obtain ⟨h1,h2⟩ := foreign_calc h.height h.reach h.alpha_small h.gamma_small'
    h.candidate.saving hk.saving ht hh
  have aux : ∀ x y g a b : Rat, x ≤ y+b → y ≤ 4*g*a → b ≤ g*a → x ≤ 5*g*a := by
    intros; grind
  exact ⟨h1,h2,aux _ _ _ _ _ (hk.arms.shorter hn hk.profile) h2 hk.saving⟩
end Instance.TrailSystem.BandHit
end ConstrainedForest
