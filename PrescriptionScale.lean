import ResidualVector
/-! A common set of numerical conditions for reserving all labels in either pass. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)}
open Cuts Allocation
variable {b η : Rat} {K : Nat} {N : Decomposer (Link I)} {l : Request I} {x : Draw I}

theorem recovery_factor {η ρ w : Rat} (he : 0 ≤ η) (hf : 1-η ≤ ρ)
    (hw : 2*η ≤ w) (hc : w ≤ 1/2) : 0 < ρ ∧ 1/ρ ≤ 1+w := by
  have h1 : 0 < ρ := by grind
  refine ⟨h1,?_⟩
  apply Rat.le_of_mul_le_mul_right _ h1
  rw [inv_right h1]
  have h2 := Rat.mul_le_mul_of_nonneg_right (show w ≤ 1 by grind) he
  have h3 := Rat.mul_le_mul_of_nonneg_left hf (show 0 ≤ 1+w by grind)
  grind

theorem label_scale {k Z K p t j : Rat} (hk : 0 ≤ k) (hk' : k ≤ K) (hp : 0 < p)
    (hz : Z ≤ 2*k*k) (hs : 2*(2*K*K*p) ≤ j) (hj : j ≤ 1)
    (hb : 2*(2*K*K*p)*K ≤ t) : 0 < 1-Z*p ∧ 2*(Z*p) ≤ j ∧ 2*(Z*p)*k ≤ t := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hk' hk
  have h2 := Rat.mul_le_mul_of_nonneg_left hk' (Rat.le_trans hk hk')
  have h3 := Rat.mul_le_mul_of_nonneg_right (show Z ≤ 2*K*K by grind) (Rat.le_of_lt hp)
  have h4 := Rat.mul_le_mul_of_nonneg_right h3 hk
  have h5 := Rat.mul_le_mul_of_nonneg_left hk' (Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 2) (Rat.le_trans hk hk'))
      (Rat.le_trans hk hk')) (Rat.le_of_lt hp))
  grind

structure PrescriptionScale (K : Nat) (b η j t p w : Rat) : Prop where
  surplus : b ≤ 1
  error : 0 ≤ η
  leeway : 2*η ≤ w
  half : w ≤ 1/2
  slope : j ≤ 1
  positive : 0 < p
  sets : 2*(2*(K:Rat)*(K:Rat)*p) ≤ j
  slots : 2*(2*(K:Rat)*(K:Rat)*p)*(K:Rat) ≤ t

theorem PrescriptionScale.cost (r : PrescriptionScale K b η j t p w)
    (hl : q.Legal) (hk : q.kids.length ≤ K) (G : FG.Graph I.Cut) :
    0 < Law.remainder (requests q G) p ∧ 2*(((requests q G).length:Rat)*p) ≤ j ∧
    2*(((requests q G).length:Rat)*p)*q.k ≤ t :=
  label_scale Rat.natCast_nonneg (Rat.natCast_le_natCast.mpr hk) r.positive
    (requests_bound q G hl) r.sets r.slope r.slots
end ConstrainedForest.Instance.TrailSystem
