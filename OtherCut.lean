import MissWitness
/-! The market value of the missed-path certificate equals a sum of off-owner cuts. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

def nonlocalCut (q r : Branch I.n) :=
  if r=q then 0 else H.sourceCut d M r (H.splitLabel d M L a S q)
def missValue (Q : Book I.n) (r : Branch I.n) (x z : Node I.n) :=
  rs Q fun q => if r=q then 0 else ind (up (H.splitLabel d M L a S q) x != up (H.splitLabel d M L a S q) z)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

theorem missValue_nn (Q : Book I.n) (r : Branch I.n) (x z : Node I.n) :
    0 ≤ H.missValue d M L a S Q r x z := by
  unfold missValue
  apply rs_nonneg
  intro q _
  split
  · exact Rat.le_refl
  · exact ind_nonneg _

theorem missValue_eq (r : Branch I.n) (Q : Book I.n) :
    evaluate (H.market d M) (fun x z => ind (r.owns x z)*H.missValue d M L a S Q r x z) =
      rs Q (fun q => H.nonlocalCut d M L a S q r) := by
  unfold missValue
  simp only [←rs_smul]
  rw [eval_sum]
  apply rs_congr
  intro q _
  dsimp only [nonlocalCut]
  by_cases he : r=q
  · simp only [if_pos he,Rat.mul_zero,evaluate,rs_zero]
  · simp only [if_neg he,sourceCut,Planar.both]
end ConstrainedForest.Instance.TrailSystem
