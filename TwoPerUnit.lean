import PrefixScore
/-! No score band can contain three different prefix colors, in any list order. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG Sampled Planar
variable {R : Book I.n} {u w₀ : Branch I.n}
namespace Gathered
variable (g : H.Gathered d M L a S v x z R) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M))
include g t h hi ht

theorem no_unit_triple
    (hc : ∀ r ∈ R, τ ≤ H.pathScore d M L a S v x r ∧ H.pathScore d M L a S v x r < τ+1)
    (hq : q ∈ R) (hr : r ∈ R) (hv : u ∈ R)
    (h1 : ¬H.SamePrefix d M L a S q r) (h2 : ¬H.SamePrefix d M L a S r u)
    (h3 : ¬H.SamePrefix d M L a S q u) : False := by
  have h1' := Lit.different_symm h1
  have h2' := Lit.different_symm h2
  have h3' := Lit.different_symm h3
  rcases g.ordered t hq hr with hqr|hrq
  · rcases g.ordered t hr hv with hrv|hvr
    · exact g.score_triple t h hi ht hq hr hv hqr hrv h1 h2 h3 hc
    rcases g.ordered t hq hv with hqv|hvq
    · exact g.score_triple t h hi ht hq hv hr hqv hvr h3 h2' h1 hc
    · exact g.score_triple t h hi ht hv hq hr hvq hqr h3' h1 h2' hc
  · rcases g.ordered t hq hv with hqv|hvq
    · exact g.score_triple t h hi ht hr hq hv hrq hqv h1' h3 h2 hc
    rcases g.ordered t hr hv with hrv|hvr
    · exact g.score_triple t h hi ht hr hv hq hrv hvq h2 h3' h1' hc
    · exact g.score_triple t h hi ht hv hr hq hvr hrq h2' h1' h3' hc


theorem two_per_unit (hp : R.Pairwise (fun q r => ¬H.SamePrefix d M L a S q r))
    (hc : ∀ r ∈ R, τ ≤ H.pathScore d M L a S v x r ∧ H.pathScore d M L a S v x r < τ+1) :
    R.length ≤ 2 := by
  cases R with
  | nil => simp
  | cons q R =>
    cases R with
    | nil => simp
    | cons r R =>
      cases R with
      | nil => simp
      | cons u R =>
        have h1 := (List.pairwise_cons.mp hp).1 r List.mem_cons_self
        have h2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 u List.mem_cons_self
        have h3 := (List.pairwise_cons.mp hp).1 u (List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim (g.no_unit_triple t h hi ht hc (q:=q) (r:=r) (u:=u)
          (by simp) (by simp) (by simp) h1 h2 h3)
#print axioms two_per_unit

end Gathered
end ConstrainedForest.Instance.TrailSystem
