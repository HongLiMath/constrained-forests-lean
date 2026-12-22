import BidWeights
/-! Orient every requested cut by the end piece specified by a bit. -/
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

def requestWing (q : Branch I.n) (b : Bool) :=
  wing o.child (H.splitLabel d M L a S q)
    ((verts (H.tip d M L a j S o b)).any (H.splitLabel d M L a S q))
def endLaw (r : Branch I.n) (b : Bool) := H.offerAt d M L a r (straddles (H.tip d M L a j S o b))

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

theorem tip_live (ho : o ∈ H.posts d M L a j S) (b : Bool) :
    Live (H.tip d M L a j S o b) :=
  ((post_bright ho).line t h).end_live t h hi (post_iff.mp ho).2 b

theorem end_orientation (ho : o ∈ H.posts d M L a j S) (hq : q ∈ H.stops d M L a j S o)
    (b : Bool) :
    sub (H.tip d M L a j S o b) (H.requestWing d M L a j S o q b) ∧
      disj (H.tip d M L a j S o (!b)) (H.requestWing d M L a j S o q b) := by
  have hg : ∃ c, sub (H.tip d M L a j S o b) (wing o.child (H.splitLabel d M L a S q) c) ∧
      sub (H.tip d M L a j S o (!b)) (wing o.child (H.splitLabel d M L a S q) (!c)) := by
    obtain ⟨c,hu,hv⟩ := t.tip_split h hi ho hq
    cases b with
    | true => exact ⟨c,hu,hv⟩
    | false => exact ⟨!c,hv,by rw [Bool.not_not];exact hu⟩
  obtain ⟨c,hu,hv⟩ := hg
  have he : (verts (H.tip d M L a j S o b)).any (H.splitLabel d M L a S q)=c := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x,hx,h'⟩
      exact (wing_iff.mp (hu _ (mem_verts.mp hx))).2.symm.trans h'
    · intro hc
      obtain ⟨x,hx⟩ := t.tip_live h hi ho b
      exact ⟨x,mem_verts.mpr hx,(wing_iff.mp (hu x hx)).2.trans hc⟩
  rw [requestWing,he]
  exact ⟨hu,fun x hx => disj_symm (wing_disj _ _ _) x (hv x hx)⟩

theorem port_offer (hj : j ∈ levels) (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o r v) (hf : H.TrailBound d) (b : Bool) :
    H.BidLaw d M L a j r (straddles (H.tip d M L a j S o b))
      (H.endLaw d M L a j S o r b) := by
  apply t.end_offer h hf (serving_ord ho hp).1
  obtain ⟨q,hq,c,hc⟩ := flank_iff.mp (t.tip_wing h hi (retained_post ho) b)
  rw [hc]
  exact (t.pair_support h hi hj (retained_post ho) hp).serves _ hq c

omit t h hi in
theorem request_mem (hq : q ∈ H.stops d M L a j S o) (b : Bool) :
    H.requestWing d M L a j S o q b ∈ H.allWings d M L a S o.child (H.stops d M L a j S o) :=
  flank_iff.mpr ⟨q,hq,_,rfl⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem
