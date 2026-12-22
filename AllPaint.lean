import RestrictedPaint
/-! Add the three charges at all sources under the block. Neither the tree nor the cut list is used to select the row. -/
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

theorem source_dye (hw : H.Drawn d M L a S X A Q) (hx : H.Marking d M X)
    (ht : ∀ i, H.recordedCut d M L a A (X i)<1)
    (hr : r ∈ H.sourceBook L a) (hs : sub r.top A) :
    H.sourcePaint d M L a X r ≤
      (2*χ*forkCount M S Q r + rs Q (fun q => H.nonlocalCut d M L a S q r)) +
      (H.regCharge d M L a (X 0) r + H.regCharge d M L a (X 1) r) := by
  cases hf : sourceFlag L a r.top with
  | true =>
    exact Rat.le_trans (t.binary_paint h hw (ordinary_iff.mpr ⟨hr,hf⟩) hs)
      ((show ∀ x y : Rat, 0 ≤ y → x ≤ x+y by intros;grind) _ _
        (Rat.add_nonneg (t.prepared.table_nonnegative h _ _ hr)
          (t.prepared.table_nonnegative h _ _ hr)))
  | false =>
    apply Rat.le_trans (t.prepared.region_price h hx hr hf hs ht)
    apply (show ∀ x y : Rat, 0 ≤ x → y ≤ x+y by intros;grind)
    exact Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt chi_pos)) (fork_nn M S Q r))
      (rs_nonneg fun q _ => nonlocal_nn h q r)

theorem all_paint (hw : H.Drawn d M L a S X A Q) (hx : H.Marking d M X)
    (ht : ∀ i, H.recordedCut d M L a A (X i)<1) :
    H.blockPaint d M L a X A ≤
      (2*χ*((cutPairs Q).length:Rat) + rs Q (fun q => H.plainTrace d M L a S q A)) +
      (H.recordedCut d M L a A (X 0) + H.recordedCut d M L a A (X 1)) := by
  have he := branch_le (L:=H.sourceBook L a) (A:=A)
    (f:=H.sourcePaint d M L a X) (g:=fun r =>
      (2*χ*forkCount M S Q r + rs Q (fun q => H.nonlocalCut d M L a S q r)) +
      (H.regCharge d M L a (X 0) r + H.regCharge d M L a (X 1) r))
    (fun _ hr hs => t.source_dye h hw hx ht hr hs)
  rw [branch_add,branch_add,branch_add,branch_swap] at he
  refine Rat.le_trans he (price_add (price_add ?_ ?_) Rat.le_refl)
  · rw [branch_as,rs_smul,←branch_as]
    exact Rat.mul_le_mul_of_nonneg_left (t.fork_total A Q)
      (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt chi_pos))
  · exact rs_mono (fun _ hq => t.other_sum h (hw.owned _ hq).1 (hw.owned _ hq).2)

end Sampled
end ConstrainedForest.Instance.TrailSystem
