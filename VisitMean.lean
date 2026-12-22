import VisitLaw
/-! Several edges from a single draw are charged together via the capacity theorem. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi hn

theorem flow_bound (hr : InSet (H.sourceBook L a) R) (U : I.Cut) :
    flowIn R U (H.sourceLaw d M L a N) ≤
    (1+sourceSlack)*rs R (fun r => H.sourceCut d M r U) := by
  rw [←rs_smul]
  apply rs_mono
  intro r hmem
  have hx := (t.prepared.source_capacity h hi hn (hr r hmem)).event_bound (fun e => e.across U)
  simp only [Rat.mul_assoc,rs_smul] at hx
  rw [sourceCut_sum]
  exact hx

theorem visit_bound (hr : InSet (H.sourceBook L a) R) (U : I.Cut) :
    visit R U (H.sourceLaw d M L a N) ≤
    (1+sourceSlack)*rs R (fun r => H.sourceCut d M r U) :=
  Rat.le_trans (visit_flow (fun _ hx => t.slot_valid h hi hn (hr _ hx)) _) (t.flow_bound h hi hn hr U)

omit hi hn in
theorem senior_capacity (ha : IsBlock H.P (H.sourceBook L a) A) (hs : sub U A) :
    rs (H.seniors L a A) (fun r => H.sourceCut d M r U) ≤ H.arrival d M A U :=
  t.entering_sources h (t.senior_simple A) senior_in (fun _ hr =>
    t.upstream_of_external ha (senior_in _ hr) (superior_iff.mp (senior_iff.mp hr).2).2) hs

omit t h hi hn in
theorem slack_factor : 0 ≤ 1+sourceSlack :=
  (show ∀ x : Rat, 0<x → 0≤1+x by intros;grind) _ slack_bounds.2.1

theorem lane_mean (hc : H.Corridor d M L a S A Q τ) (hp : 0 ≤ τ) :
    visit (H.seniors L a A) (H.midLane d M L a S A Q) (H.sourceLaw d M L a N) ≤
      (1+sourceSlack)*(2*τ+3*uPower 90) :=
  Rat.le_trans (t.visit_bound h hi hn senior_in _)
    (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans
      (t.senior_capacity h hc.block (Corridor.mid_sub _ _ _ _ _ _ _ _))
      (hc.mid_charge t h hi hp)) slack_factor)

theorem flow_top (hr : r ∈ H.sourceBook L a) :
    flowIn (H.seniors L a r.top) r.top (H.sourceLaw d M L a N) ≤
    (1+sourceSlack)*(2+uPower 90) := by
  have hz := (t.prepared.source_bounds h hi hr).2
  rw [Strata.excess,Strata.degree,market_cut] at hz
  have hw := t.senior_capacity h (t.joined.is_block hr) (sub_refl _)
  rw [arrives_all] at hw
  exact Rat.le_trans (t.flow_bound h hi hn senior_in _)
    (Rat.mul_le_mul_of_nonneg_left ((show ∀ x y u : Rat, x≤y → y-2≤u → x≤2+u by
      intros;grind) _ _ _ hw hz) slack_factor)

end Sampled
end ConstrainedForest.Instance.TrailSystem
