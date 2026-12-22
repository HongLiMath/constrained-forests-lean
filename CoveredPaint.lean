import GreenDebits
/-! Rule (ii) paid by an arbitrary witness function on missed links. -/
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

variable {f : Node I.n → Node I.n → Rat}
theorem covered_paint (hn : ∀ x y, 0 ≤ f x y)
    (hf : ∀ x z, q.owns (some x) (some z)=true → hue X x≠c → hue X z≠c →
      1 ≤ f (some x) (some z)) :
    H.sourcePaint d M L a X q ≤ χ*H.nodeMass d M q +
      evaluate (H.market d M) (fun x y => ind (q.owns x y)*f x y) := by
  let g' := fun x y => ind (q.owns x y)*(χ + f x y)
  have he : evaluate (H.market d M) g' = χ*H.nodeMass d M q +
      evaluate (H.market d M) (fun x y => ind (q.owns x y)*f x y) := by
    rw [nodeMass,Strata.load,←eval_mul,←eval_add]
    congr 1
    funext x y
    dsimp [g']
    rw [Rat.mul_add,Rat.mul_comm _ χ]
  rw [←he]
  apply Rat.le_trans _ (trail_lower h (f:=g') (fun x y =>
    Rat.mul_nonneg (ind_nonneg _) (Rat.add_nonneg (Rat.le_of_lt chi_pos) (hn x y))))
  apply Rat.le_trans (rs_mono (xs:=H.atSource d L a q) (fun _ hj =>
    solid_price (M:=M) (X:=X) (atSource_iff.mp hj).1 c))
  rw [rs_smul,rs_swap]
  exact Rat.mul_le_mul_of_nonneg_left (rs_mono fun _ hp => g.green_debit h hp hn hf)
    (Rat.le_of_lt I.copy_pos)
#print axioms covered_paint

end Prepared
end ConstrainedForest.Instance.TrailSystem
