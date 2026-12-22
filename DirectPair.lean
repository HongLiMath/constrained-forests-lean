import TwoSides
/-! The two ordinary bids certify a principal proposal whenever all cross-block tests return zero. -/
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

variable {σ σ' : Rise I.n → Bool} {U₀ V₀ : Bool → I.Cut}

variable {A₁ : Trades I (Branch I.n)} {op : Law (Move I)} {δ : Bool} {o₁ o₂ : Rise I.n}

variable {θ : Branch I.n → Rise I.n → Bool} {Ω : Branch I.n → Law (Move I)}

variable {ν : Law (Move I)} {P₀ : Move I → Bool}

variable {π' : Edge I.Vertex → Bool}

def directPair (r : Branch I.n) (B₁ B₂ : Bid I) : Move I where
  main := fun _ => B₁.edge
  extra := [B₂.edge]
  roads := [B₁.edge,B₂.edge]
  debit := B₁.excess+rent r+B₂.excess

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
include t h hi ht

omit t h hi ht in
theorem same_mix (ha : straddles U i=straddles V i) :
    mixCut U V i.1=mixCut U V i.2 := by
  apply Classical.byContradiction
  intro he
  have hh := straddles_eq.mpr he
  rw [straddles_mix,ha] at hh
  simp at hh

theorem direct_proposal (hr : r ∈ H.ordList L a) (hz : H.CrossZero d M L a j S r σ)
    (ha : PricedBid d r B₁) (hb : PricedBid d r B₂)
    (h1 : H.Reaches d M L a j S r (fun o => !(σ o)) B₁.edge)
    (h2 : H.Reaches d M L a j S r σ B₂.edge) :
    H.PartialMove d M L a j S r σ [r] (directPair r B₁ B₂) := by
  have hp := Rat.le_of_lt (t.ord_pos hr)
  refine ⟨(fun _ he => by rw [List.mem_singleton.mp he];exact ha.owns),?_,fun _ he => he,
    Rat.add_nonneg (Rat.add_nonneg ha.nn (room_nn _ hp)) hb.nn,?_,?_,?_⟩
  · intro i he
    rcases List.mem_cons.mp he with rfl|he
    · exact t.quote_ends h hr ha
    rw [List.mem_singleton.mp he]
    exact t.quote_ends h hr hb
  · simp only [directPair,rs_cons,rs_nil,Rat.add_zero]
    exact (show ∀ a b p x y k : Rat, a≤p+x → b≤p+y → p≤k → a+b≤p+(x+k+y) by intros;grind)
      _ _ _ _ _ _ ha.fits hb.fits (price_room _ hp)
  · intro q hq i he
    rw [List.mem_singleton.mp he]
    exact t.main_stays h hi hr ha.owns h1 hq
  intro q hq
  have hh := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hb.owns).1
  have hs := (t.joined.member _ (ordinary_iff.mp hr).1).1
  have hc := t.second_crosses h hi hr hb.owns h2 hq
  refine ⟨B₂.edge,List.mem_cons_self,hs _ hh.1,hs _ hh.2,hc,?_⟩
  intro v hv he
  refine ⟨?_,t.cross_suffices h hi ht hz hq hv⟩
  intro i hi'
  rw [List.mem_singleton.mp hi']
  exact same_mix (hc.trans he.symm)

end Sampled
end ConstrainedForest.Instance.TrailSystem
