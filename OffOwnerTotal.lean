import BranchCombine
/-! No off-owner terminal crossing can be charged twice, even with ties and multiple capacities. -/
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

theorem all_source_cuts (A U : I.Cut) :
    branchSum (H.sourceBook L a) A (fun r => H.sourceCut d M r U) ≤ H.internalCut d M A U := by
  unfold sourceCut internalCut
  rw [branch_as,←eval_sum (H.market d M) (belowList (H.sourceBook L a) A)
    (fun x y r => ind (r.owns x y && (up U x != up U y)))]
  unfold evaluate
  apply rs_mono
  intro i he
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.placed.market_ok h.ready).nn i he)
  dsimp only
  rw [←branch_as]
  exact subcut_bound t.joined A U i.x i.y

theorem other_sum (hq : q ∈ H.ordList L a) (hs : sub q.top A) :
    branchSum (H.sourceBook L a) A (H.nonlocalCut d M L a S q) ≤
      H.plainTrace d M L a S q A := by
  have he : H.sourceCut d M q (H.splitLabel d M L a S q)=H.nodeMass d M q := by
    unfold sourceCut nodeMass Strata.load
    congr 1
    funext x y
    cases ho : q.owns x y with
    | false => rfl
    | true =>
      have hv := hitInside_iff.mp ((t.origin_iff hq _ _).trans ho)
      rw [bne_iff_ne.mpr hv.2.2];rfl
  have hv := t.all_source_cuts h A (H.splitLabel d M L a S q)
  rw [←branch_erase _ _ t.joined.unique (ordinary_iff.mp hq).1 hs,he] at hv
  exact (show ∀ x y z : Rat, x+y ≤ z → x ≤ z-y by intros;grind) _ _ _ hv
#print axioms other_sum

end Sampled
end ConstrainedForest.Instance.TrailSystem
