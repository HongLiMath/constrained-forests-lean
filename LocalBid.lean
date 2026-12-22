import ServiceCount
/-! Select a terminal edge proportionally to its original capacity, conditional on a specified test. -/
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


structure Bid (I : Instance) where
  edge : Edge I.Vertex
  excess : Rat

def bid (r : Branch I.n) (e : Link I) : Bid I :=
  ⟨graphEnd (ends M) e,H.sourcePrice d L a r e⟩
def pool (r : Branch I.n) (π : Edge I.Vertex → Bool) :=
  (H.localList d M r).filter fun e => π (graphEnd (ends M) e)
def poolMass (r : Branch I.n) (π : Edge I.Vertex → Bool) := rs (H.pool d M r π) (Link.rate H)
def offerAt (r : Branch I.n) (π : Edge I.Vertex → Bool) :=
  (Law.proportional (H.pool d M r π) (Link.rate H)).push (H.bid d M L a r)

structure PricedBid (r : Branch I.n) (b : Bid I) : Prop where
  owns : r.owns (some b.edge.1) (some b.edge.2)=true
  nn : 0 ≤ b.excess
  fits : actualFee d b.edge ≤ r.p+b.excess

structure BidLaw (r : Branch I.n) (π : Edge I.Vertex → Bool) (m : Law (Bid I)) : Prop where
  valid : m.Valid
  gives : ∀ b, m.Occurs b → PricedBid d r b ∧ π b.edge=true
  fee : betaAt j*m.mean Bid.excess ≤ H.sourceJ d M L a r
  crosses : ∀ U, betaAt j*m.event (fun b => straddles U b.edge) ≤ H.sourceCut d M r U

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

omit h in
theorem bid_flag (hr : r ∈ H.ordList L a) (he : e ∈ H.localList d M r) (U : I.Cut) :
    straddles U (graphEnd (ends M) e)=e.across U := by
  obtain ⟨h1,h2,_⟩ := end_info M (t.ord_legal hr) (e:=e) (List.mem_filter.mp he).2
  rw [Link.across,h1,h2];rfl

omit h in
theorem bid_amount (hr : r ∈ H.ordList L a) (U : I.Cut) :
    H.poolMass d M r (straddles U)=H.sourceCut d M r U := by
  rw [poolMass,pool,rs_filter,sourceCut_sum]
  apply rs_congr
  intro e he
  rw [t.bid_flag hr he U,Rat.mul_comm]

omit h in
theorem bid_fits (hf : H.TrailBound d) (hr : r ∈ H.ordList L a) (he : e ∈ H.localList d M r) :
    PricedBid d r (H.bid d M L a r e) := by
  have hw := (ordinary_iff.mp hr).1
  have ht := from_inventory hf (t.joined.member _ hw).1 (t.ord_legal hr) he
  have hh := Rat.le_trans ht.price (e.length_bound H d)
  rw [t.prepared.ticket_split hw he,sourceFace,if_pos (ordinary_iff.mp hr).2] at hh
  refine ⟨?_,t.prepared.source_price_nn hw _ he,hh⟩
  change r.owns (some ((ends M).left e)) (some ((ends M).right e))=true
  rw [←ht.source,←ht.target]
  exact (List.mem_filter.mp he).2

omit t in
theorem pool_nn (r : Branch I.n) (π : Edge I.Vertex → Bool) :
    Nonnegative (H.pool d M r π) (Link.rate H) :=
  fun _ he => h.placed.local_rate_nn h.ready _ _ (List.mem_filter.mp he).1

end Sampled
end ConstrainedForest.Instance.TrailSystem
