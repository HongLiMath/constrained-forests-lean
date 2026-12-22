import OuterPaint
/-! A solid color pays at most the foreign fraction and the full mass of uncovered green paths. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

def greenBill (c : Color 2) (j : Key I) (p : Trail I) :=
  ind (H.green d j p)*χ+H.pathMiss d X j (fun _ => c) p

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

theorem forced_bound (hj : j ∈ H.groups d) (w : Bool) :
    ind (w && H.retain d j)*H.bGreen d j ≤
      I.copySize*rs H.G (fun p => ind (H.green d j p)*χ) := by
  have hn := Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (b_count_nn (H:=H) (d:=d) (j:=j))
  cases he : H.retain d j with
  | false =>
    simp [green,he,Rat.zero_mul,Rat.mul_zero]
    exact Rat.le_refl
  | true =>
    have hb := (retained_bounds (retained_iff.mpr ⟨hj,he⟩)).2
    have ht : I.copySize * rs H.G (fun p => ind (H.green d j p)*χ) = χ*H.mGreen d j := by
      simp only [green,he,Bool.true_and,rs_mul,mGreen,mCount]
      exact (show ∀ x y z : Rat, x*(y*z)=z*(x*y) by intros;grind) _ _ _
    rw [ht]
    exact Rat.le_trans ((show ∀ i a : Rat, i ≤ 1 → 0 ≤ a → i*a ≤ a by
      intro i a hi ha
      have hh := Rat.mul_le_mul_of_nonneg_right hi ha
      rw [Rat.one_mul] at hh
      exact hh) _ _ (ind_le _) hn) hb

theorem solid_price (hj : j ∈ H.groups d) (c : Color 2) :
    H.paintPrice d M X j ≤ I.copySize*rs H.G (H.greenBill d X c j) := by
  apply Rat.le_trans (paint_min (H.solid_available d M X j c))
  rw [localPaint,changes_const,Rat.mul_zero,Rat.zero_add]
  unfold greenBill
  rw [rs_add,Rat.mul_add]
  exact price_add (forced_bound hj _) Rat.le_refl

theorem greenBill_zero (he : H.green d j p=false) :
    H.greenBill d X c j p=0 := by
  unfold greenBill pathMiss
  split <;> simp [he,Rat.zero_mul]
end ConstrainedForest.Instance.TrailSystem
