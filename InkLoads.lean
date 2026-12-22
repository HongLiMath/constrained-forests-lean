import BinaryPaintBill
/-! The coloring changes on a table link only if at least one of the selected cuts separates its endpoints. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

theorem Drawn.load (hw : H.Drawn d M L a S X A Q) {z : ConstrainedForest.Links I.n}
    (hz : legal A z) (i : Fin 2) :
    loadOn z (X i) ≤ rs Q (fun q => loadOn z (H.splitLabel d M L a S q)) := by
  unfold loadOn ConstrainedForest.boundary
  rw [rs_swap Q]
  apply rs_mono
  intro e he
  obtain ⟨hx,hy,hn⟩ := hz e he
  rw [rs_mul]
  apply Rat.mul_le_mul_of_nonneg_right _ hn
  by_cases hh : X i e.x=X i e.y
  · rw [hh]
    simp only [bne_self_eq_false,ind_false]
    exact rs_nonneg (fun _ _ => ind_nonneg _)
  obtain ⟨q,hq,ht⟩ := hw.trace _ _ _ hx hy hh
  apply Rat.le_trans _ (rs_ge (fun _ _ => ind_nonneg _) hq)
  rw [bne_iff_ne.mpr ht,ind_true]
  exact ind_le _

theorem Arena.table_price (h : H.Arena d M s) (hx : H.Marking d M X)
    (hj : j ∈ H.groups d) (ht : ∀ i, loadOn (H.tracker d M j) (X i)<1) :
    H.paintPrice d M X j ≤ totalLoad (I:=I) X (H.tracker d M j) := by
  apply paint_table h.ready
  intro i
  apply Rat.le_trans (h.placed.track_cover h.ready hj (hx.small i) (ht i))
  rw [tracker,load_add]
  exact (show ∀ x y : Rat, 0 ≤ y → x ≤ x+y by intros;grind) _ _
    (units_valid.load _)

theorem tracked_ink (X : Fin 2 → I.Cut) (z : ConstrainedForest.Links I.n) :
    totalLoad (I:=I) X z = loadOn z (X 0)+loadOn z (X 1) := sum_finTwo _
end ConstrainedForest.Instance.TrailSystem
