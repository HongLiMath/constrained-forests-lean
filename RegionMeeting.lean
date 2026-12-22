import HighestRegion
/-! Collect a subfamily in one sparse region. Each edge is low at the boundary child that contains it. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 
variable (E₀ : CircuitFinder)

structure Gathered (v : Branch I.n) (x z : I.Vertex) (R : Book I.n) : Prop where
  source : v ∈ H.regionList L a
  sparse : H.sparseAt d M L a S v.top=true
  fst : v.top x=true
  snd : v.top z=true
  ord : InSet (H.ordList L a) R
  path : ∀ q ∈ R, straddles (H.splitLabel d M L a S q) (x,z)=true
  low : ∀ q ∈ R, ∃ A ∈ v.kids, q ∈ H.lowEdges d M L a S A
  pair : ∀ q ∈ R, ∀ r ∈ R, loadOn (H.regionVector d M L a false v)
    (mixCut (H.splitLabel d M L a S q) (H.splitLabel d M L a S r)) ≤ 1/64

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

omit ha he in
theorem local_vector_le (b : Bool) (hv : v ∈ H.regionList L a) (X : I.Cut) :
    loadOn (H.regionVector d M L a b v) X ≤ loadOn (H.regionAux d M L a b) X := by
  rw [regionAux,loadOn,loadOn,ConstrainedForest.boundary,ConstrainedForest.boundary,rs_flat]
  exact rs_ge (fun _ hr => (t.vector_legal h (proper_region.mp hr).1 b).load X) hv

omit ha he in
theorem meet_low (hv : v ∈ H.regionList L a) (hq : q ∈ H.ordList L a)
    (hc : v.top x=true) (hd : v.top z=true)
    (hp : straddles (H.splitLabel d M L a S q) (x,z)=true)
    (ho : o ∈ H.liveSteps d M L a j q S)
    (hm : ConstrainedForest.mass v.top ≤ ConstrainedForest.mass o.parent.top) :
    ∃ A ∈ v.kids, q ∈ H.lowEdges d M L a S A := by
  obtain ⟨hv',hv''⟩ := proper_region.mp hv
  obtain ⟨hq',hq''⟩ := ordinary_iff.mp hq
  have hs : sub q.top v.top := by
    apply Classical.byContradiction
    intro hn
    exact straddles_eq.mp hp (t.away_constant hq (t.joined.is_block hv') hn _
      (mem_verts.mpr hc) _ (mem_verts.mpr hd))
  have hn : q≠v := by rintro rfl;exact Bool.noConfusion (hv''.symm.trans hq'')
  obtain ⟨A,ha,hs⟩ := t.joined.descendant hq' hv' hn hs
  obtain ⟨ho,hp⟩ := step_live.mp ho
  have ht := (t.region_pos h ho hp).2.2
  exact ⟨A,ha,t.low_descend h hq ho hv' ha hs hm
    (Rat.le_trans (Rat.le_of_lt ht) (Rat.le_trans (eta_large j)
      ((show ∀ b e t : Rat, 0 < b → b+e ≤ t → e ≤ t by intros;grind) _ _ _ (beta_pos j)
        (step_room j))))⟩

theorem full_local_cut (hv : v ∈ H.regionList L a)
    (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (hc : H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) q =
      H.cycleKey d M L a S (H.regionGraph d M L a j S E₀) r) :
    loadOn (H.regionVector d M L a false v)
      (mixCut (H.splitLabel d M L a S q) (H.splitLabel d M L a S r)) ≤ 1/64 := by
  have ht := t.round_difference h ha he false hq hr hc
  rw [regLimit,if_neg (by decide : ¬false=true),
    show (2:Rat)*(1/128)=1/64 by decide +kernel] at ht
  exact Rat.le_trans (t.local_vector_le h false hv _) (Rat.le_of_lt ht)

end Sampled
end ConstrainedForest.Instance.TrailSystem
