import LocalSilence
/-! A single short link leaving the marked child and a pair followed by a short exit are both covered. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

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

theorem link_silent (hm : ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q D)
    (hr : r ∈ hiddenBook L a) (hs : sub r.top D) (ha : A ∈ r.kids)
    (hq : q ∈ H.shortMarks d M L a S r.top A)
    (hx : r.top x=true) (hz : r.top z=true) (hn : ¬(A x=true ∧ A z=true)) (hp : d x z ≤ 10*r.p) :
    H.splitLabel d M L a S q x=H.splitLabel d M L a S q z := by
  cases hv : A z with
  | false => exact t.outside_silent h hm hr hs ha hq hx hz hv hp
  | true =>
    have hu := sub_trans (t.prepared.history.member _ (hidden_iff.mp hr).1).1 h.placed.contained
    rw [h.placed.sym (hu _ hx) (hu _ hz)] at hp
    exact (t.outside_silent h hm hr hs ha hq hz hx
      (Bool.eq_false_iff.mpr fun he => hn ⟨he,hv⟩) hp).symm

theorem triple_silent (hm : ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q D)
    (hr : r ∈ hiddenBook L a) (hs : sub r.top D) (ha : A ∈ r.kids)
    (hq : q ∈ H.shortMarks d M L a S r.top A)
    (hx : r.top x=true) (hy : r.top y'=true) (hz : r.top z=true)
    (hn : ¬(A x=true ∧ A y'=true ∧ A z=true)) (hp : d x y' ≤ 10*r.p) (hu : d y' z ≤ 10*r.p) :
    H.splitLabel d M L a S q x=H.splitLabel d M L a S q y' := by
  cases hv : A z with
  | false =>
    exact (walk_silent (w:=⟨x,y',z⟩) hm hr hs ha hq
      (options_iff.mpr ⟨hx,hy,hz,hv,hp,hu⟩)).1
  | true => exact t.link_silent h hm hr hs ha hq hx hy (fun he => hn ⟨he.1,he.2,hv⟩) hp

end Sampled
end ConstrainedForest.Instance.TrailSystem
