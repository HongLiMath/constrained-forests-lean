import AllPaint
/-! A single bound for one, two, or three cuts. The ordinary and regional debits use the same augmented trace. -/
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

theorem table_trace (hw : H.Drawn d M L a S X A Q) (i : Fin 2) :
    H.recordedCut d M L a A (X i) ≤ rs Q (fun q => H.augTrace d M L a S q A) :=
  Rat.le_trans (t.prepared.recorded_control h hw i)
    (rs_mono fun _ hq => t.reg_le h (hw.owned _ hq).1 (hw.owned _ hq).2)

theorem drawn_charge (hw : H.Drawn d M L a S X A Q) (hx : H.Marking d M X)
    (ht : rs Q (fun q => H.augTrace d M L a S q A)<1) :
    H.blockPaint d M L a X A ≤
      2*χ*((cutPairs Q).length:Rat) + 2*rs Q (fun q => H.augTrace d M L a S q A) := by
  have he := t.all_paint h hw hx (fun i => le_lt (t.table_trace h hw i) ht)
  have hu := t.prepared.recorded_control h hw 0
  have hv := t.prepared.recorded_control h hw 1
  have hn := rs_nonneg (xs:=Q) (f:=fun q => H.plainTrace d M L a S q A)
    (fun q hq => t.trace_nn h (hw.owned _ hq).1 (hw.owned _ hq).2)
  simp only [augTrace,rs_add]
  exact (show ∀ x k a b u v : Rat, x ≤ k+a+(u+v) → u ≤ b → v ≤ b → 0 ≤ a →
    x ≤ k+2*(a+b) by intros;grind) _ _ _ _ _ _ he hu hv hn

theorem drawn_total (hw : H.Drawn d M L a S X A Q) (hx : H.Marking d M X)
    (ht : rs Q (fun q => H.augTrace d M L a S q A)<1)
    (ha : IsBlock H.P (H.sourceBook L a) A) (hs : ∀ i, sub (X i) A) :
    H.paintTotal d M X ≤ 2*χ*((cutPairs Q).length:Rat) +
      2*rs Q (fun q => H.augTrace d M L a S q A) :=
  Rat.le_trans (t.paint_support h ha hs) (t.drawn_charge h hw hx ht)
#print axioms drawn_total

end Sampled
end ConstrainedForest.Instance.TrailSystem
