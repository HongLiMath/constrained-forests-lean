import ForkTotal
/-! The local bound charges one small foreign budget per branching source. -/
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

theorem binary_paint (hw : H.Drawn d M L a S X A Q) (hr : r ∈ H.ordList L a)
    (hs : sub r.top A) : H.sourcePaint d M L a X r ≤
      2*χ*forkCount M S Q r + rs Q (fun q => H.nonlocalCut d M L a S q r) := by
  by_cases hp : 0 < H.sourcePaint d M L a X r
  · apply Rat.le_trans (t.ordinary_paint h hw hr hs)
    apply price_add _ Rat.le_refl
    have hm : H.nodeMass d M r ≤ 2 :=
      (show ∀ m u : Rat, m ≤ 1+u → u < 1 → m ≤ 2 by intros;grind)
        _ _ (t.rep_mass h hr).2 (up_small (by decide))
    have hh := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt chi_pos)
    have hf := Rat.mul_le_mul_of_nonneg_left (t.paint_fork h hw hr hs hp) (Rat.le_of_lt chi_pos)
    exact (show ∀ y z w : Rat, w ≤ y*2 → y*1 ≤ y*z → w ≤ 2*y*z by
      intros;grind) _ _ _ hh hf
  · exact Rat.le_trans (Rat.not_lt.mp hp) (Rat.add_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt chi_pos)) (fork_nn M S Q r))
      (rs_nonneg fun q _ => nonlocal_nn h q r))
#print axioms binary_paint
#print axioms fork_total

end Sampled
end ConstrainedForest.Instance.TrailSystem
