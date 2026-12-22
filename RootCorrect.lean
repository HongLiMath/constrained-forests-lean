import RootOrganization
/-! The visible-root operations preserve the certified old cuts outside the two replacing groups. -/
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
include t h hi hf

theorem root_bids (hj : j ∈ levels) (ho : o ∈ H.nearPosts d M L a j S) :
    H.BidLaw d M L a j (H.nearHead d M L a j S o) (straddles (H.tip d M L a j S o true))
      (H.endLaw d M L a j S o (H.nearHead d M L a j S o) true) ∧
    H.BidLaw d M L a j (H.nearMate d M L a j S o) (straddles (H.tip d M L a j S o false))
      (H.endLaw d M L a j S o (H.nearMate d M L a j S o) false) :=
  ⟨t.port_offer h hi hj (near_iff.mp ho).1 (near_key ho).1 hf true,
   t.port_offer h hi hj (near_iff.mp ho).1 (partner_swap (near_key ho).1) hf false⟩

include ht in
theorem root_correct (hj : j ∈ levels) :
    Correct H d M L a S (H.rootMoves d M L a j S) := by
  refine ⟨t.root_organized h j,?_,?_,?_⟩
  · intro o ho
    obtain ⟨u,v⟩ := t.root_bids hf h hi hj ho
    exact combine_valid u.valid v.valid _
  · intro o ho m hm
    obtain ⟨u,v⟩ := t.root_bids hf h hi hj ho
    obtain ⟨x,hx,y,hy,rfl⟩ := combine_cases hm
    have hp := (near_key ho).1
    have hr := serving_ord (near_iff.mp ho).1 hp
    exact t.pair_change h hr.1 (serving_ord (near_iff.mp ho).1 (partner_swap hp)).1 rfl (partner_apart hp) (u.gives _ hx).1 (v.gives _ hy).1
  intro o ho m hm q hq
  obtain ⟨u,v⟩ := t.root_bids hf h hi hj ho
  obtain ⟨x,hx,y,hy,rfl⟩ := combine_cases hm
  obtain ⟨hp,hv⟩ := near_key ho
  have hk := (near_iff.mp ho).1
  refine ⟨fun _ he hc => t.outer_old hk hp hq he hc,?_,t.outer_cross hk hp hq,
    .inl ⟨(fun _ he => by cases he),t.outer_zero h hi ht hj hk hp hv hq⟩⟩
  intro e he
  have hn : H.nearMate d M L a j S o ≠ H.nearHead d M L a j S o := Ne.symm (partner_apart hp)
  simp only [rootMoves,List.map_cons,List.map_nil,topMove,if_neg hn,
    List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact t.first_lands h hi hk hp hq (u.gives _ hx).1.owns (u.gives _ hx).2
  exact t.second_lands h hi hk hp hq (v.gives _ hy).1.owns (v.gives _ hy).2

end Sampled
end ConstrainedForest.Instance.TrailSystem
