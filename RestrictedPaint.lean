import InkLoads
/-! The total restricted charge of each color is bounded by the recorded loads on the cut edges. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s)
include g h

theorem recorded_control (hw : H.Drawn d M L a S X A Q) (i : Fin 2) :
    H.recordedCut d M L a A (X i) ≤
      rs Q (fun q => H.recordedCut d M L a A (H.splitLabel d M L a S q)) := by
  unfold recordedCut
  rw [←branch_swap _ _ _ (fun r q => H.regCharge d M L a (H.splitLabel d M L a S q) r)]
  apply branch_le
  intro r _ hs
  unfold regCharge
  cases hh : sourceFlag L a r.top with
  | true =>
    simp only [if_true,rs_zero]
    exact Rat.le_refl
  | false =>
    simp only [Bool.false_eq_true,if_false]
    rw [rs_swap Q]
    exact rs_mono fun _ hj => hw.load ((g.table_legal h hj).widen hs) i

theorem charge_inside (hr : r ∈ H.sourceBook L a) (hs : sub r.top A) (U : I.Cut) :
    H.regCharge d M L a U r ≤ H.recordedCut d M L a A U := by
  rw [recordedCut,branch_as]
  exact rs_ge (fun _ hm => g.table_nonnegative h U _ (belowList_iff.mp hm).1)
    (belowList_iff.mpr ⟨hr,hs⟩)

theorem region_price (hx : H.Marking d M X) (hr : r ∈ H.sourceBook L a)
    (hf : sourceFlag L a r.top=false) (hs : sub r.top A)
    (ht : ∀ i, H.recordedCut d M L a A (X i)<1) :
    H.sourcePaint d M L a X r ≤
      H.regCharge d M L a (X 0) r + H.regCharge d M L a (X 1) r := by
  simp only [sourcePaint,regCharge,hf,Bool.false_eq_true,if_false,←rs_add]
  apply rs_mono
  intro j hj
  rw [←tracked_ink]
  apply h.table_price hx (atSource_iff.mp hj).1
  intro i
  apply le_lt _ (ht i)
  apply Rat.le_trans _ (g.charge_inside h hr hs _)
  rw [regCharge,if_neg (by simp [hf])]
  exact rs_ge (fun _ hm => (g.table_legal h hm).load _) hj

end Prepared
end ConstrainedForest.Instance.TrailSystem
