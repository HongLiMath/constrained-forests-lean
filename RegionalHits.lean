import CommonLeg
/-! Every regional target is hit. Two targets with equal crossing codes have a small parity difference in both vectors. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 
variable (E₀ : CircuitFinder)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}
variable {E : Leg I.Vertex} {Z₀ : ConstrainedForest.Links I.n}

open Rect
variable {E₀} (ha : Asinowski) (he : Hierholzer E₀)
include ha he

theorem region_hit (hf : H.TrailBound d) (hq : q ∈ H.regionTargets d M L a j S) :
    ∃ i ∈ H.regionGraph d M L a j S E₀, straddles (H.splitLabel d M L a S q) i=true := by
  have ho := (regional_iff.mp hq).1
  rcases t.regional_witness h hf hq with ⟨v,_,i,hi,_,_,hx⟩|hb
  · exact ⟨_,local_paid _ hi,hx⟩
  apply Classical.byContradiction
  intro hn
  have hs : Stable (H.regionRound d M L a j S E₀ true) (H.splitLabel d M L a S q) := by
    intro i hi
    exact Classical.byContradiction fun hn' => hn ⟨_,round_paid true _ hi,straddles_eq.mpr hn'⟩
  have ht := ((t.region_cover h ha he j true).bound _ hs).1 (t.tree.width_one (t.rep_mem ho))
  have hh := le_lt (t.live_le h ho j _) ht
  exact (show ∀ x a b : Rat, 0 < b → 16777216*b=a → x < b → a ≤ 128*x → False by
    intros;grind) _ _ _ (limit_pos j true) (limit_scale j) hh hb

theorem round_difference (b : Bool) (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (hc : H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) q =
      H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) r) :
    loadOn (H.regionAux d M L a b) (mixCut (H.splitLabel d M L a S q)
      (H.splitLabel d M L a S r)) < 2*regLimit j b :=
  (t.region_cover h ha he j b).difference (limit_pos _ _) t.tree
    (t.rep_mem hq) (t.rep_mem hr) (round_paid b) hc

theorem region_difference (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (hc : H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) q =
      H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) r) :
    loadOn (H.liveLinks d M L a j q S) (mixCut (H.splitLabel d M L a S q)
      (H.splitLabel d M L a S r)) ≤ 2*regLimit j true :=
  Rat.le_trans (t.live_le h hq _ _) (Rat.le_of_lt (t.round_difference h ha he true hq hr hc))
#print axioms region_hit

end Sampled
end ConstrainedForest.Instance.TrailSystem
