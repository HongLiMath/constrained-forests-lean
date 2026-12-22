import IncidenceColors
/-! The normalized incompatibility row is exactly a bounded metric
on colors. The union of its physical parts has the prescribed requirement. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint Kruskal BSet
variable {I : Instance} {l : Nat} {X : Fin l → I.Cut} {C : I.Vertex → Color l}
    {y : I.Point} {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {s : I.Site}
    {A : Palette I (Color l)}
theorem conflict_coeff (hr : I.allRequired (cellOf C) = true)
    (hu : ∀ i j, I.f (cup (cellOf C i) (cellOf C j)) = I.f (cup (X i) (X j)))
    (e : Fin I.m) :
    ((I.pack C hr).coef e : Rat) = 4*quarter I X (C (I.left e)) (C (I.right e)) := by
  have he : (I.pack C hr).bad e = conflict I X (C (I.left e)) (C (I.right e)) := by
    apply Bool.eq_iff_iff.mpr
    rw [Packing.bad_iff,conflict_iff]
    simp only [pack,hu]
    simp only [cellOf,decide_eq_true_eq]
  have ht : ((I.pack C hr).num e:Rat) = exposure (C (I.left e)) (C (I.right e)) :=
    Packing.num_cast _ _
  rw [Packing.coef_cast,ht,he,quarter,← Rat.mul_assoc,
    show (4:Rat)*(1/4)=1 by decide +kernel,Rat.one_mul]

theorem conflict_lower (hl : 0 < l) (hr : I.allRequired (cellOf C) = true)
    (hu : ∀ i j, I.f (cup (cellOf C i) (cellOf C j)) = I.f (cup (X i) (X j)))
    (ht : I.Tested y (I.conflictRows C)) :
    (l:Rat) ≤ rs (List.finRange I.m) (fun e =>
       y e * quarter I X (C (I.left e)) (C (I.right e))) := by
  apply Rat.le_of_mul_le_mul_left _ (by decide +kernel : (0:Rat) < 4)
  apply Rat.le_trans (conflict_test ht hl hr)
  rw [← rs_smul]
  apply rs_mono_fin
  intro e
  change y e*((I.pack C hr).coef e:Rat) ≤ _
  rw [conflict_coeff hr hu,← Rat.mul_assoc,Rat.mul_comm (y e) 4,Rat.mul_assoc]
  exact Rat.le_refl

theorem Arena.conflict (h : H.Arena d M s) (hx : H.Marking d M X)
    (he : A.terminal = hue X) (ha : A.Pure H d)
    (ht : I.Tested s.y (I.conflictRows (A.original H d none))) (hl : 0 < l)
    (hr : ∀ i, I.f (X i) = true) :
    (l:Rat) ≤ A.estimate H d none (quarter I X) + 10*A.B₁ H d + H.overhead s := by
  have hw := quarter_valid I X
  have hh := ha.fits hw.toTest
  have hm := ha.vector none h.good h.split h.placed _ hw.toTest
  have hu := Palette.to_original none h.good h.split h.placed A hw
  refine Rat.le_trans ?_ (Rat.le_trans hu hm)
  rw [Palette.actual_eq]
  exact conflict_lower hl (require_iff.mpr (fun i => (h.single_req hx hh he i).trans (hr i)))
    (h.joint_req hx hh he) ht.scaled
end ConstrainedForest.Instance.TrailSystem
