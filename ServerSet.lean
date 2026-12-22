import MateLanding
/-! The principal proposal extends to a joint proposal with all other serving groups, by induction on the request list. -/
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

def supplement (r : Branch I.n) (σ : Rise I.n → Bool) (ν : Law (Move I)) (E : List (Rise I.n)) :=
  E.foldr (fun o u =>
    let v := H.mate d M L a j o r
    (H.endLaw d M L a j S o v (!(σ o))).combine u (enroll v)) ν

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

theorem supplement_rule (hj : j ∈ levels) (hf : H.TrailBound d)
    (hb : H.PartialRule d M L a j S r σ [r] ν)
    (hh : InSet (H.inbox d M L a j S r) E)
    (hd : (r::E.map (fun o => H.mate d M L a j o r)).Nodup) :
    H.PartialRule d M L a j S r σ (r::E.map (fun o => H.mate d M L a j o r))
      (H.supplement d M L a j S r σ ν E) := by
  induction E with
  | nil => exact hb
  | cons o E ih =>
    rw [List.map_cons,List.nodup_cons,List.nodup_cons] at hd
    have ho := hh o List.mem_cons_self
    have hu := in_kept ho
    have hp := partner_swap (in_partner ho)
    have ha := t.port_offer h hi hj hu hp hf (!(σ o))
    have h' := ih (fun _ he => hh _ (List.mem_cons_of_mem _ he))
      (List.nodup_cons.mpr ⟨fun h => hd.1 (List.mem_cons_of_mem _ h),hd.2.2⟩)
    have hn : H.mate d M L a j o r ∉ r::E.map (fun o => H.mate d M L a j o r) := by
      intro h
      rcases List.mem_cons.mp h with he|he
      · exact partner_apart hp he
      exact hd.2.1 he
    exact t.enroll_rule h (register_tail hn) (serving_ord hu hp).1 h' ha
      (fun _ he _ hq => t.mate_safe h hi hj ho (ha.gives _ he).1.owns (ha.gives _ he).2 hq)

theorem all_partners (hj : j ∈ levels) (hf : H.TrailBound d)
    (hb : H.PartialRule d M L a j S r σ [r] ν) :
    H.PartialRule d M L a j S r σ (H.team d M L a j S r)
      (H.supplement d M L a j S r σ ν (H.inbox d M L a j S r)) :=
  t.supplement_rule h hi hj hf hb (fun _ he => he) (t.team_simple h hi hj _)

end Sampled
end ConstrainedForest.Instance.TrailSystem
