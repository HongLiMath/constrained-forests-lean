import RegionOrder
/-! Crossings inside boundary children are charged to at most two low traces. Other crossings are charged only at the source. -/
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
include g t

theorem child_increment (hq : q ∈ R) (ha : A ∈ v.kids) (hs : sub q.top A)
    {p l : Node I.n} (hn : v.owns p l=false) :
    ind (hitInside v.top (H.splitLabel d M L a S q) p l)=
      ind (hitInside A (H.splitLabel d M L a S q) p l) := by
  rw [child_hit (t.joined.member _ g.regional).2.1 ha
    (fun _ hb hd => t.plain_off_path (g.ord _ hq) g.regional ha hs hb hd),
    hn,Bool.false_and,ind_false,Rat.add_zero]

theorem interval_edge (hq : q ∈ R) (ha : A ∈ v.kids) (hs : sub q.top A)
    (hr : r ∈ R) (hb : B ∈ v.kids) (hu : sub r.top B) (p l : Node I.n) :
    let D := H.intervalAt d M L a S v x q r
    ind (hitInside v.top D p l) ≤ ind (v.owns p l && (up D p != up D l)) +
      (ind (hitInside A (H.splitLabel d M L a S q) p l) +
      ind (hitInside B (H.splitLabel d M L a S r) p l)) := by
  dsimp only
  cases hn : v.owns p l with
  | true =>
    rw [Bool.true_and]
    refine Rat.le_trans (ind_mono (fun hh => ((Bool.and_eq_true _ _).mp hh).2)) ?_
    exact (show ∀ a b c : Rat, 0 ≤ b → 0 ≤ c → a ≤ a+(b+c) by intros;grind)
      _ _ _ (ind_nonneg _) (ind_nonneg _)
  | false =>
    rw [Bool.false_and,ind_false,Rat.zero_add,←g.child_increment t hq ha hs hn,
      ←g.child_increment t hr hb hu hn]
    exact Arena.hit_diff _ _ _ _ _ _ _

include h
theorem interval_inside (hq : q ∈ R) (ha : A ∈ v.kids) (hs : sub q.top A)
    (hr : r ∈ R) (hb : B ∈ v.kids) (hu : sub r.top B) :
    let D := H.intervalAt d M L a S v x q r
    H.internalCut d M v.top D ≤ H.sourceCut d M v D +
      (H.internalCut d M A (H.splitLabel d M L a S q) +
       H.internalCut d M B (H.splitLabel d M L a S r)) := by
  dsimp only
  rw [internalCut,sourceCut,internalCut,internalCut,←eval_add,←eval_add]
  unfold evaluate
  exact rs_mono fun i hi => Rat.mul_le_mul_of_nonneg_left
    (g.interval_edge t hq ha hs hr hb hu i.x i.y) ((h.placed.market_ok h.ready).nn _ hi)

end Gathered
end ConstrainedForest.Instance.TrailSystem
