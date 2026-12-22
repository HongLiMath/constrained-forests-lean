import ExtraServer
/-! Each partner pays for a fresh representative that misses every requested side. -/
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

theorem enroll_move (hd : Register (I:=I) v R Q) (hv : v ∈ H.ordList L a)
    (hm : H.PartialMove d M L a j S r σ R m) (hb : PricedBid d v B₁)
    (hx : ∀ q ∈ H.tasks d M L a j S r, H.claimSide d M L a j S r σ q B₁.edge.1=
      H.claimSide d M L a j S r σ q B₁.edge.2) :
    H.PartialMove d M L a j S r σ Q (enroll v B₁ m) := by
  refine ⟨?_,?_,?_,Rat.add_nonneg hb.nn hm.nonneg,?_,?_,hm.paired⟩
  · intro w hw
    rcases (hd.entry _).mp hw with rfl|hh
    · simpa only [enroll,if_true] using hb.owns
    have hn : w≠v := fun h => hd.fresh (h ▸ hh)
    simp only [enroll,if_neg hn]
    exact hm.valid _ hh
  · intro i he
    rcases List.mem_cons.mp he with rfl|he
    · exact t.quote_ends h hv hb
    exact hm.actual i he
  · intro Y hs i he
    rcases extra_edges hd he with rfl|he
    · exact hs _ List.mem_cons_self
    exact hm.realizes _ (fun _ hi => hs _ (List.mem_cons_of_mem _ hi)) _ he
  · rw [hd.sum]
    simp only [enroll,rs_cons]
    exact (show ∀ a b c d x y : Rat, a≤b+c → d≤x+y → a+d≤b+x+(c+y) by intros;grind)
      _ _ _ _ _ _ hb.fits hm.budget
  intro q hq i he
  rcases extra_main hd he with rfl|he
  · exact hx _ hq
  exact hm.safe q hq i he

end Sampled
end ConstrainedForest.Instance.TrailSystem
