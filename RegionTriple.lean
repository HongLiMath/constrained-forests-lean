import RegionIntervals
/-! Any three distinct prefix colors in path order consume one exterior attachment or a fixed amount of entering capacity. -/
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

theorem region_triple (hq : q ∈ R) (hr : r ∈ R) (hu : u ∈ R)
    (hs : sub (H.nearEnd d M L a S v x q) (H.nearEnd d M L a S v x r))
    (hk : sub (H.nearEnd d M L a S v x r) (H.nearEnd d M L a S v x u))
    (h1 : ¬H.SamePrefix d M L a S q r) (h2 : ¬H.SamePrefix d M L a S r u)
    (h3 : ¬H.SamePrefix d M L a S q u)
    (hp : emptyPort (H.sampleTree d M L a S) v.top (H.intervalAt d M L a S v x q u)=true)
    (he : 100*H.arrival d M v.top (H.intervalAt d M L a S v x q u) ≤ 1) : False := by
  have hw := g.subset (Q:=[q,r,u]) (by
    intro p hq'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq'
    rcases hq' with rfl|rfl|rfl <;> assumption)
  obtain ⟨hd,hc⟩ := intervals hs hk
  obtain ⟨hA,hB⟩ := interval_parts hc
  have h0 := g.region_nonzero t hq hr hs h1 (emptyPort_sub hp hA)
  have h4 := g.region_nonzero t hr hu hk h2 (emptyPort_sub hp hB)
  have h5 := g.region_nonzero t hq hu (sub_trans hs hk) h3 hp
  exact hw.pair_exclude t h hi ht (by simp) hd
    (interval_code (by simp) (by simp)) (interval_code (by simp) (by simp))
    h0 h4 (by rw [hc];exact h5)
    (g.region_degree t h hq hr hs (arrival_part h hA he))
    (g.region_degree t h hr hu hk (arrival_part h hB he))
    (by rw [hc];exact g.region_degree t h hq hu (sub_trans hs hk) he)
    (g.interval_load t h hq hr hs) (g.interval_load t h hr hu hk)
#print axioms region_triple

end Gathered
end ConstrainedForest.Instance.TrailSystem
