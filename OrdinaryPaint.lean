import OtherCut
/-! The two charges for an ordinary source reduce to a foreign fraction and off-owner trace increments. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG
namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

theorem ordinary_paint (hw : H.Drawn d M L a S X A Q) (hr : r ∈ H.ordList L a)
    (hs : sub r.top A) : H.sourcePaint d M L a X r ≤
      χ*H.nodeMass d M r + rs Q (fun q => H.nonlocalCut d M L a S q r) := by
  rw [←missValue_eq]
  apply t.prepared.covered_paint h (c:=hue X (repEdge M S r).1) (H.missValue_nn Q r)
  intro x z ho he hf
  obtain ⟨q,hq,hn,hq'⟩ := t.miss_witness hw hr hs ho he hf
  unfold missValue
  apply Rat.le_trans _ (rs_ge _ hq)
  · simp [hn,up,bne_iff_ne.mpr hq']
    exact Rat.le_refl
  · intro v _
    split
    · exact Rat.le_refl
    · exact ind_nonneg _

omit t in
theorem nonlocal_nn (q r : Branch I.n) : 0 ≤ H.nonlocalCut d M L a S q r := by
  unfold nonlocalCut
  split
  · exact Rat.le_refl
  · exact h.source_nonneg _ _

end Sampled
end ConstrainedForest.Instance.TrailSystem
