import ForkMove
/-! Enough fractional stars give an unconditional four-way repair with controlled endpoint marginals. -/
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

theorem fork_rule (hj : j ∈ levels) (he : H.inbox d M L a j S r=[o,o'])
    (hu : betaAt j≤(H.shipments d M r (H.gate d M L a j S σ o o')).total) :
    H.PartialRule d M L a j S r σ [r] (H.forkRule d M r (H.gate d M L a j S σ o o')) := by
  have hm := fork_valid h hu
  have hr := in_ord (pair_members he).1
  refine ⟨hm.push _,?_,?_,?_⟩
  · rintro _ ⟨i,hi',rfl⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hi'
    exact t.fork_move h hi ht hj he (fork_draw g.val ⟨_,hg,rfl⟩ (portQuota_nn h r))
  · intro X hs
    rw [rs_cons,rs_nil,Rat.add_zero]
    exact Rat.le_trans (t.fork_contact h hr hs hu)
      ((show ∀ x : Rat, 0≤x → x≤32*x by intros;grind) _ (h.source_nonneg _ _))
  rw [forkRule,mean_push,rs_cons,rs_nil,Rat.add_zero]
  simp only [Fork.propose,hm.constant]
  exact (show ∀ x y z : Rat, 0≤z → x*(y-y)≤32*z by intros;grind)
    _ _ _ (t.prepared.region_j_nn h (ordinary_iff.mp hr).1)
#print axioms fork_rule

end Sampled
end ConstrainedForest.Instance.TrailSystem
