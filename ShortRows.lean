import ForkContradiction
/-! Test every possible pair of secondary wings for the realized tree whenever the star packing is short. -/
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

open GreedyPort
variable {x₁ x₂ y₂ z₁ z₂ : I.Vertex} {A' B' : I.Cut}

variable {D₀ : Gates I} {g g' : Fork I} {L₀ : List (Fork I)}

variable {D₁ : Gates I} {k₀ k₁ : Key I} {p₀ : Trail I} {y₃ : I.Vertex}

open FourWay
variable {a₀ : I.Cut} {Z₀ : Fin 2 → I.Cut}

variable {J : List (Key I)} {Φ₀ : Key I → Trail I → Rat} {Φ : Key I → Pin I → Color 2}

def shortTest (r : Branch I.n) (o o' : Rise I.n) (q v : Branch I.n) :=
  let σ := H.endsAt d M L a j S r o o'
  H.forkRows d M L a r (H.remaining d M L a j S r o o') (gateChild r o.child)
    (duo (H.requestWing d M L a j S o q (σ o)) (H.requestWing d M L a j S o' v (σ o')))
def shortRows := (H.ordList L a).flatMap fun r =>
  match H.inbox d M L a j S r with
  | [o,o'] =>
    if (H.shipments d M r (H.matchedGate d M L a j S r o o')).total<betaAt j then
      (H.stops d M L a j S o).flatMap fun q =>
        (H.stops d M L a j S o').flatMap fun v => H.shortTest d M L a j S r o o' q v
    else []
  | _ => []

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
include t h hi

omit t h hi in
theorem tested_short (ht : I.Tested y (H.shortRows d M L a j S))
    (hs : H.ShortShip d M L a j S r o o') (hq : q ∈ H.stops d M L a j S o)
    (hv : v ∈ H.stops d M L a j S o') :
    I.Tested y (H.shortTest d M L a j S r o o' q v) := by
  apply ht.sub
  intro i hi
  have hr := in_ord (pair_members hs.1).1
  apply List.mem_flatMap.mpr
  refine ⟨_,hr,?_⟩
  rw [hs.1]
  simp only [if_pos hs.2]
  exact List.mem_flatMap.mpr ⟨_,hq,List.mem_flatMap.mpr ⟨_,hv,hi⟩⟩

omit t h hi in
theorem mix_separate (hh : disj U V) : mixCut U V=cup U V := by
  funext x
  cases hu : U x
  · simp [mixCut,cup,hu]
  simp [mixCut,cup,hu,hh _ hu]

theorem short_zero (hj : j ∈ levels) (ht : I.Tested s.y (H.shortRows d M L a j S))
    (hs : H.ShortShip d M L a j S r o o') :
    H.CrossZero d M L a j S r (H.endsAt d M L a j S r o o') := by
  apply cross_all hs.1
  intro q hq v hv
  let σ := H.endsAt d M L a j S r o o'
  have hu := request_mem hq (σ o)
  have hw := request_mem hv (σ o')
  obtain ⟨ho,hd⟩ := pair_members hs.1
  have ha := retained_post (in_kept ho)
  have hb := retained_post (in_kept hd)
  obtain ⟨hx,h0,h1,hl,hr,he⟩ := t.wing_charges h hi hj ho hd (t.pair_ne hs.1) hu hw
  have hf := Rat.le_trans (t.match_size h hi hj hs.1).1 (t.cell_shared h (in_ord ho)
    hx.disjoint (t.end_orientation h hi ha hq _).1 (t.end_orientation h hi hb hv _).1)
  have hz := t.fork_zero h hi hj (in_ord ho) (in_little ho) (t.short_ready h hi hj hs)
    (t.short_colors h hi hj hs.1 hq hv) hx (tested_short ht hs hq hv) h0 h1 hl hr hf he
  have hdis := hx.disjoint
  simp only [duo_left,duo_right] at hdis hz
  change H.need (mixCut (H.requestWing d M L a j S o q (σ o))
      (H.requestWing d M L a j S o' v (σ o')))=false
  rw [mix_separate hdis]
  exact need_zero (sub_cup (sub_trans (Bright.inside hu) (t.joined.subset_block (post_bright ha).block))
    (sub_trans (Bright.inside hw) (t.joined.subset_block (post_bright hb).block))) hz

end Sampled
end ConstrainedForest.Instance.TrailSystem
