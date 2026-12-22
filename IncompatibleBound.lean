import MarketRows
/-! Simultaneous test of every incompatible pair. Inserting all
nonnegative-capacity links before expanding the metric row avoids
a separate estimate for deleted links. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal
variable {I : Instance} {l : Nat} {H : I.TrailSystem} {d : Table I.n}
    {M : Engine I} {s : I.Site} {X : Fin l → I.Cut} {A : Palette I (Color l)}
    (h : H.Arena d M s)

include h
theorem Arena.market_compare (he : A.terminal = hue X)
    {w : Color l → Color l → Rat} (hw : Charge w) :
    A.prescribed H none w ≤ H.onColors d M X w := by
  have hh := h.placed.market_ge h.ready A none hw
  rw [he] at hh
  exact hh

theorem Arena.estimate_compare (he : A.terminal = hue X)
    {w : Color l → Color l → Rat} (hw : Charge w) :
    A.estimate H d none w ≤ H.onColors d M X w :=
  Rat.le_trans (Palette.forecast_le none A H d hw) (h.market_compare he hw)

theorem Arena.incompatible (hx : H.Marking d M X) (he : A.terminal = hue X)
    (ho : A.outer = M.paint H.P (H.exterior d) X) (ha : A.Pure H d)
    (ht : I.Tested s.y (I.conflictRows (A.original H d none)))
    (hr : ∀ i, I.f (X i) = true) :
    H.incompatible d M X ≤ 52*H.surpluses d M X + 5*H.overhead s := by
  have hn := A.B₁_nn H d
  have hb := h.first hx ho
  have hy := h.overhead_nn
  by_cases hl : 0 < l
  · have hh := h.conflict hx he ha ht hl hr
    have hc := h.estimate_compare he (quarter_valid I X)
    exact (show ∀ x y v a b u r : Rat,
      0 ≤ a → a ≤ b → 0 ≤ r → v ≤ x+10*a+r → x ≤ y → 4*y=2*b+4*v-u →
      u ≤ 52*b+5*r by intros; grind) _ _ _ _ _ _ _ hn hb hy hh hc hx.quarter_total
  · have hz : ∀ i : Fin l, False := fun i => hl (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    have hu : H.incompatible d M X = 0 := by
      apply rs_eq_zero
      intro e _
      have ht : ∀ a b, TrailSystem.conflict I X a b = false := fun _ _ => Bool.eq_false_iff.mpr fun h =>
        hz (Exists.choose ((conflict_iff I X).mp h))
      simp only [ht,ind_false,Rat.mul_zero]
    rw [hu]
    exact Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_trans hn hb))
      (Rat.mul_nonneg (by decide +kernel) hy)

theorem Arena.partition {Y : Fin 2 → I.Cut} {B : Palette I (Color 2)}
    (hx : H.Marking d M Y) (he : B.terminal = hue Y) (ha : B.Fits H d ink)
    (ht : I.Tested s.y (I.tripleRows (B.original H d none)))
    (h0 : I.f (Y 0) = true) (h1 : I.f (Y 1) = true) (h2 : I.f (cup (Y 0) (Y 1)) = true) :
    4 ≤ H.onColors d M Y ink + 10*B.error H d + H.overhead s :=
  Rat.le_trans (h.triple hx he ha ht h0 h1 h2)
    (Rat.add_le_add_right.mpr (Rat.add_le_add_right.mpr (h.market_compare he (plain _))))
end ConstrainedForest.Instance.TrailSystem
#print axioms ConstrainedForest.Instance.TrailSystem.Arena.incompatible
