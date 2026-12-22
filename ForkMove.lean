import CFForkPairs
/-! An actual four-arm star induces a safe partial move without assuming that different secondary pieces have a zero union. -/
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

theorem fork_move (hj : j ∈ levels) (he : H.inbox d M L a j S r=[o,o'])
    (hg : g ∈ H.forks d r (H.gate d M L a j S σ o o')) :
    H.PartialMove d M L a j S r σ [r] (g.propose r) := by
  obtain ⟨ho,hd⟩ := pair_members he
  have hu := retained_post (in_kept ho)
  have hv := retained_post (in_kept hd)
  have hr := in_ord ho
  obtain ⟨hk,h1,h2,h3,h4,h5⟩ := fork_mem.mp hg
  have ha : H.LocalPair d M L a j S σ o (g.lp,g.ls) := ⟨h1,h2⟩
  have hb : H.LocalPair d M L a j S σ o' (g.rp,g.rs') := ⟨h3,h4⟩
  have hx := t.tip_sub h hi hu _ _ ha.1
  have hz := t.tip_sub h hi hv _ _ hb.1
  have hn := t.pair_ne he
  have hw := t.opposing_owner h hi hj ho hd hn hx hz
  refine ⟨?_,?_,fun _ hs => fork_join r hs,room_nn _ (Rat.le_of_lt (t.ord_pos hr)),?_,?_,?_⟩
  · intro v hh
    rw [List.mem_singleton.mp hh];exact hw
  · intro i hi'
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hi'
    refine ⟨mem_verts.mpr hk,mem_verts.mpr (h.placed.contained _ ?_)⟩
    simp only [Fork.ports,List.mem_cons,List.not_mem_nil,or_false] at hx'
    rcases hx' with rfl|rfl|rfl|rfl
    · exact t.tip_inside h hi hu _ _ ha.1
    · exact t.tip_inside h hi hu _ _ ha.2
    · exact t.tip_inside h hi hv _ _ hb.1
    exact t.tip_inside h hi hv _ _ hb.2
  · simp only [Fork.propose,fork_cost,rs_cons,rs_nil,Rat.add_zero]
    exact h5
  · intro q hq i hi'
    rw [List.mem_singleton.mp hi']
    have hA := disj_symm (t.inbox_apart h hi hj ho hd hn) _ hz
    have hB := t.inbox_apart h hi hj ho hd hn _ hx
    have hC : H.tip d M L a j S o (!(σ o)) g.rp=false :=
      Bool.eq_false_iff.mpr fun a => Bool.noConfusion (hA.symm.trans (t.tip_sub h hi hu _ _ a))
    have hD : H.tip d M L a j S o' (!(σ o')) g.lp=false :=
      Bool.eq_false_iff.mpr fun a => Bool.noConfusion (hB.symm.trans (t.tip_sub h hi hv _ _ a))
    apply t.main_stays h hi hr hw _ hq
    apply two_reaches he
    change ((H.tip d M L a j S o (!(σ o)) g.lp != H.tip d M L a j S o (!(σ o)) g.rp) &&
      (H.tip d M L a j S o' (!(σ o')) g.lp != H.tip d M L a j S o' (!(σ o')) g.rp)) = true
    rw [hC,hD,show H.tip d M L a j S o (!(σ o)) g.lp=true from ha.1,
      show H.tip d M L a j S o' (!(σ o')) g.rp=true from hb.1]
    rfl
  apply t.fork_pairs h hi ht hj
  · intro u hh
    simp only [he,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl
    · exact ⟨_,List.mem_cons_self,ha⟩
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,hb⟩
  intro i hi'
  rcases List.mem_cons.mp hi' with rfl|hi'
  · exact ⟨_,ho,ha⟩
  rw [List.mem_singleton.mp hi']
  exact ⟨_,hd,hb⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem
