import TwoDraws
/-! A root operation buys two independent replacements, one at each end, without a secondary connection. -/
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

variable {A₀ : Trades I (Rise I.n)} {π' : Edge I.Vertex → Bool} (hf : H.TrailBound d)

def zeroMove (M : Engine I) : Move I := ⟨fun _ => (M.root,M.root),[],[],0⟩
def topMove (v : Branch I.n) (x y : Bid I) : Move I where
  main := fun q => if q=v then x.edge else y.edge
  extra := []
  roads := [x.edge,y.edge]
  debit := x.excess+y.excess
def nearMate := H.mate d M L a j o (H.nearHead d M L a j S o)
def rootMoves : Trades I (Rise I.n) where
  slots := H.nearPosts d M L a j S
  used := fun o => [H.nearHead d M L a j S o,H.nearMate d M L a j S o]
  wanted := H.stops d M L a j S
  sideAt := fun o => H.outerUnion d M L a j S o (H.nearHead d M L a j S o)
  law := fun o => (H.endLaw d M L a j S o (H.nearHead d M L a j S o) true).combine
    (H.endLaw d M L a j S o (H.nearMate d M L a j S o) false)
    (topMove (H.nearHead d M L a j S o))
  blank := zeroMove M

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
theorem near_family (j : Nat) : Subfamily (H.keptPosts d M L a j S) (H.nearPosts d M L a j S) :=
  Subfamily.filtered (t.retained_simple j) _

theorem quote_ends (hv : v ∈ H.ordList L a) (hb : PricedBid d v B₁) :
    B₁.edge.1 ∈ verts H.K ∧ B₁.edge.2 ∈ verts H.K := by
  have he := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hb.owns).1
  have hs := sub_trans (t.joined.member _ (ordinary_iff.mp hv).1).1 h.placed.contained
  exact ⟨mem_verts.mpr (hs _ he.1),mem_verts.mpr (hs _ he.2)⟩

omit t h in
theorem pair_exposed (hu : A₀.used o=[v,r]) (hn : v≠r) :
    A₀.exposed o (topMove v B₁ B₂)=[B₁.edge,B₂.edge] := by
  simp [exposed,hu,topMove,Ne.symm hn]

theorem pair_change (hv : v ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (hu : A₀.used o=[v,r]) (hn : v≠r) (h1 : PricedBid d v B₁) (h2 : PricedBid d r B₂) :
    Change H d A₀ o (topMove v B₁ B₂) := by
  refine ⟨?_,?_,?_,Rat.add_nonneg h1.nn h2.nn,?_⟩
  · rw [hu]
    simp [topMove,Ne.symm hn,h1.owns,h2.owns]
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact t.quote_ends h hv h1
    rw [List.mem_singleton.mp hi]
    exact t.quote_ends h hr h2
  · intro X hx;rw [pair_exposed hu hn];exact hx
  · simp only [hu,topMove,rs_cons,rs_nil,Rat.add_zero]
    exact (show ∀ x y z u v w : Rat, x≤u+v → y≤z+w → x+y≤u+z+(v+w) by intros;grind)
      _ _ _ _ _ _ h1.fits h2.fits

end Sampled
end ConstrainedForest.Instance.TrailSystem
