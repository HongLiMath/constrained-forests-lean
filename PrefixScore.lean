import EntryScore
/-! The total score is below 4400. Three different colors cannot have scores in one unit interval. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

def pathScore (v : Branch I.n) (x : I.Vertex) (q : Branch I.n) :=
  H.entry d M (H.sampleTree d M L a S) v.top (H.nearEnd d M L a S v x q)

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

omit ht in
theorem score_max (q : Branch I.n) : H.pathScore d M L a S v x q < 4400 := by
  have hh := bar_upper (t.prepared.source_bounds h hi g.regional).2
  have he : (openEdges (H.sampleTree d M L a S) v.top).length ≤ 4096 :=
    of_decide_eq_true g.sparse
  have hc : ((openEdges (H.sampleTree d M L a S) v.top).length:Rat) ≤ 4096 := by exact_mod_cast he
  apply le_lt (entry_incr h (show sub (H.nearEnd d M L a S v x q) v.top from wing_sub _ _ _))
  rw [entry_max]
  exact (show ∀ b k u : Rat, b ≤ 2+u → 1000000000*u ≤ 1 → k ≤ 4096 →
    k+100*b < 4400 by intros;grind) _ _ _ hh (up_tiny (by decide : 0<90)) hc

theorem score_triple (hq : q ∈ R) (hr : r ∈ R) (hu : u ∈ R)
    (hs : sub (H.nearEnd d M L a S v x q) (H.nearEnd d M L a S v x r))
    (hk : sub (H.nearEnd d M L a S v x r) (H.nearEnd d M L a S v x u))
    (h1 : ¬H.SamePrefix d M L a S q r) (h2 : ¬H.SamePrefix d M L a S r u)
    (h3 : ¬H.SamePrefix d M L a S q u)
    (hc : ∀ r ∈ R, τ ≤ H.pathScore d M L a S v x r ∧ H.pathScore d M L a S v x r < τ+1) :
    False := by
  have he : H.pathScore d M L a S v x u=H.pathScore d M L a S v x q+
      H.entry d M (H.sampleTree d M L a S) v.top (H.intervalAt d M L a S v x q u) := by
    rw [pathScore,pathScore,intervalAt,←entry_add (disj_symm (diff_disjoint _ _)),
      diff_union (sub_trans hs hk)]
  have hl := (show ∀ a b c t : Rat, t ≤ a → b < t+1 → b=a+c → c < 1 by intros;grind)
    _ _ _ _ (hc _ hq).1 (hc _ hu).2 he
  obtain ⟨hp,hb⟩ := light_entry h interval_sub hl
  exact g.region_triple t h hi ht hq hr hu hs hk h1 h2 h3 hp hb

end Gathered
end ConstrainedForest.Instance.TrailSystem
