import LocalBid
/-! The same lower capacity controls the expected excess and every prescribed crossing test. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

open Trades
variable {E E' : List (Rise I.n)} {m : Move I} {h₁ h₂ : Link I}

variable {π : Edge I.Vertex → Bool} {B₁ B₂ B₃ B₄ : Bid I} {m₁ m₂ : Law (Bid I)}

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
include t h

omit t in
theorem offer_control (hh : betaAt j ≤ H.poolMass d M r π)
    {f : Link I → Rat} (hf : Nonnegative (H.localList d M r) f) :
    betaAt j*(Law.proportional (H.pool d M r π) (Link.rate H)).mean f ≤
      rs (H.localList d M r) (fun i => i.rate H*f i) := by
  have hv := lt_le (beta_pos j) hh
  have hg := pool_nn h r π
  have hn := (Law.proportional_valid hg hv).lower (f:=f)
    (fun i hi => hf _ (List.mem_filter.mp (Law.proportional_mem.mp hi).1).1)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hh hn)
  rw [poolMass,Law.proportional_scaled hg hv,pool,rs_filter]
  apply rs_mono
  intro i hi
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (ind_le _) (Rat.mul_nonneg
    (h.placed.local_rate_nn h.ready _ _ hi) (hf _ hi))) (by rw [Rat.one_mul];exact Rat.le_refl)

theorem offer_spec (ht : H.TrailBound d) (hr : r ∈ H.ordList L a)
    (hh : betaAt j ≤ H.poolMass d M r π) :
    H.BidLaw d M L a j r π (H.offerAt d M L a r π) := by
  have hv := Law.proportional_valid (pool_nn h r π) (lt_le (beta_pos j) hh)
  refine ⟨hv.push _,?_,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hf,he'⟩ := List.mem_filter.mp (Law.proportional_mem.mp he).1
    exact ⟨t.bid_fits ht hr hf,he'⟩
  · rw [offerAt,mean_push]
    exact offer_control h hh (t.prepared.source_price_nn (ordinary_iff.mp hr).1)
  intro U
  rw [event,offerAt,mean_push,sourceCut_sum]
  refine Rat.le_trans (offer_control h hh (f:=fun e => ind (straddles U
    (graphEnd (ends M) e))) (fun _ _ => ind_nonneg _)) ?_
  exact rs_mono (fun e he => by rw [←t.bid_flag hr he];exact Rat.le_refl)

theorem end_offer (ht : H.TrailBound d) (hr : r ∈ H.ordList L a)
    (hh : etaAt j ≤ 2*H.sourceCut d M r U) :
    H.BidLaw d M L a j r (straddles U) (H.offerAt d M L a r (straddles U)) := by
  apply t.offer_spec h ht hr
  rw [t.bid_amount hr]
  exact (show ∀ x y : Rat, 0<x → 4096*x≤2*y → x≤y by intros;grind) _ _ (beta_pos _) hh

end Sampled
end ConstrainedForest.Instance.TrailSystem
