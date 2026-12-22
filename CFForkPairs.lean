import ForkRoads
/-! A pair joining two tips in the same block crosses precisely the deletion sides requested by that block. -/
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

def LocalPair (σ : Rise I.n → Bool) (o : Rise I.n) (i : Edge I.Vertex) :=
  H.tip d M L a j S o (!(σ o)) i.1=true ∧ H.tip d M L a j S o (σ o) i.2=true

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

theorem tip_inside (ho : o ∈ H.posts d M L a j S) (b : Bool) :
    sub (H.tip d M L a j S o b) H.P :=
  sub_trans (t.tip_sub h hi ho b) (t.joined.subset_block (post_bright ho).block)

theorem fork_hits (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hd : o' ∈ H.inbox d M L a j S r) (hi' : H.LocalPair d M L a j S σ o i)
    (hq : q ∈ H.stops d M L a j S o') :
    straddles (H.claimSide d M L a j S r σ q) i=true ↔ o=o' := by
  rw [t.claim_eq h hd hq]
  have hu := retained_post (in_kept ho)
  by_cases he : o=o'
  · subst o'
    have ht := t.end_orientation h hi hu hq (σ o)
    simp [straddles,ht.1 _ hi'.2,ht.2 _ hi'.1]
  have hs := t.inbox_apart h hi hj ho hd he
  have hx := hs _ (t.tip_sub h hi hu _ _ hi'.1)
  have hz := hs _ (t.tip_sub h hi hu _ _ hi'.2)
  simp [straddles,requestWing,wing,hx,hz,he]

include ht in
theorem fork_pairs (hj : j ∈ levels)
    (ha : ∀ o ∈ H.inbox d M L a j S r, ∃ i ∈ G, H.LocalPair d M L a j S σ o i)
    (hb : ∀ i ∈ G, ∃ o ∈ H.inbox d M L a j S r, H.LocalPair d M L a j S σ o i) :
    H.ExtraOK d M L a j S r σ G := by
  intro q hq
  obtain ⟨o,ho,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i,hi',hh⟩ := ha _ ho
  have hu := retained_post (in_kept ho)
  refine ⟨i,hi',t.tip_inside h hi hu _ _ hh.1,t.tip_inside h hi hu _ _ hh.2,
    (t.fork_hits h hi hj ho ho hh hq).mpr rfl,?_⟩
  intro v hv hhit
  obtain ⟨o',hd,hv⟩ := List.mem_flatMap.mp hv
  have he := (t.fork_hits h hi hj ho hd hh hv).mp hhit
  subst o'
  constructor
  · intro k hk
    obtain ⟨o',hd,hh'⟩ := hb k hk
    exact same_mix (Bool.eq_iff_iff.mpr ((t.fork_hits h hi hj hd ho hh' hq).trans
      (t.fork_hits h hi hj hd ho hh' hv).symm))
  rw [t.claim_eq h ho hq,t.claim_eq h ho hv]
  exact t.same_zero h hi ht hu hq hv _

end Sampled
end ConstrainedForest.Instance.TrailSystem
