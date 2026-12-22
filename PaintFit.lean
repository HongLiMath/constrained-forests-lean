import LocalPaint
/-! The two mismatch tests suffice for the physical lifting hypotheses for any selected extensions. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (X : Fin 2 → I.Cut) (j : Key I) (f : Pin I → Color 2)

def mixPaint (F : Key I → Pin I → Color 2) : Palette I (Color 2) where
  terminal := hue X
  outer := M.paint H.P (H.exterior d) X
  inner := F
  force := fun j => H.needsForce d X j (F j)
  miss := fun j => missesHue X (F j)
def cheapPaint := H.mixPaint d M X (H.brushChoice d M X)
def checkInk := I.tripleRows ((H.cheapPaint d M X).original H d none)
def paintTotal := rs (H.groups d) (H.paintPrice d M X)

variable {H d M X j f} {k g : Key I} {p : Trail I} {s : I.Site} {y : I.Point}
    {c : Color 2} {z : ConstrainedForest.Links I.n} {Y : Fin 2 → I.Cut}
    {U V A B : I.Cut} {x r : I.Vertex} {u v b : Rat}

theorem no_force (hc : ∀ k ∈ H.starts d, H.identified d k j →
    hue X k.1=hue X k.2 → f (.site k.1)=hue X k.1) : H.needsForce d X j f=false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨k,hk,hh⟩ := List.any_eq_true.mp ht
  obtain ⟨he,he',hn⟩ := of_decide_eq_true hh
  exact hn (hc _ hk he he')

theorem fits_dye (hr : H.Ready M) (X : Fin 2 → I.Cut) (F : Key I → Pin I → Color 2) :
    (H.mixPaint d M X F).Fits H d ink := by
  refine ⟨fun _ hx => M.paint_fixed _ _ _ hr.solve.cut hx,?_,?_⟩
  · intro j _ k hk he
    by_cases hf : H.needsForce d X j (F j)=true
    · exact Or.inl hf
    · right
      intro hu
      apply Classical.byContradiction
      intro hn
      exact hf (List.any_eq_true.mpr ⟨k,hk,decide_eq_true ⟨he,hu,hn⟩⟩)
  · intro j _ k _ _
    by_cases hf : missesHue X (F j) k=true
    · exact Palette.miss_ends hf (plain (Color 2)).toTest
    have hz : missesHue X (F j) k=false := Bool.eq_false_iff.mpr hf
    have hs := Rat.not_lt.mp (mt decide_eq_true hf)
    simp only [Palette.ends,mixPaint,hz,ind_false,Rat.mul_zero,Rat.add_zero]
    exact hs

theorem paint_identity (F : Key I → Pin I → Color 2) :
    let A := H.mixPaint d M X F
    A.B₂ H d+A.B₃ H d+A.B₄ H d =
      rs (H.groups d) (fun j => H.localPaint d X j (F j)) := by
  dsimp only
  unfold localPaint
  rw [rs_add,rs_add,rs_smul _ _ (fun j => rs H.G (H.pathMiss d X j (F j))),
    rs_swap (H.groups d) H.G (fun j p => H.pathMiss d X j (F j) p)]
  rfl

theorem pigment_nn (H : I.TrailSystem) (d : Table I.n)
    (X : Fin 2 → I.Cut) (j : Key I) (f : Pin I → Color 2) : 0 ≤ H.localPaint d X j f := by
  have hn : 0 ≤ I.copySize := Rat.le_of_lt I.copy_pos
  apply Rat.add_nonneg
  · exact Rat.add_nonneg (Rat.mul_nonneg hn (changes_nn _ _))
      (Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg hn b_count_nn))
  · apply Rat.mul_nonneg hn
    apply rs_nonneg
    intro p _
    unfold pathMiss
    split
    · exact Rat.le_refl
    · exact ind_nonneg _
end ConstrainedForest.Instance.TrailSystem
