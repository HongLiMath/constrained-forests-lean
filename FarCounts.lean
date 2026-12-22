import FarTeam
/-! A block contributes its price twice. Each group's price as a partner is counted at most twice. -/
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
include t

theorem principal_simple (j : Nat) : (H.principals d M L a j S).Nodup := t.ord_distinct.filter _

theorem principal_budget (j : Nat) : rs (H.principals d M L a j S) Branch.p ≤
    H.escapeCost d M L a j S := by
  have hs : InSet ((H.ordList L a).filter fun v => !H.rootFlag d M L a j S v)
      (H.principals d M L a j S) := by
    intro r hr
    obtain ⟨o,ho⟩ := principal_iff.mp hr
    exact List.mem_filter.mpr ⟨in_ord ho,by simp [in_far ho]⟩
  have hh := rs_included (t.principal_simple j) hs
    (f:=Branch.p) (fun r hr => Rat.le_of_lt (t.ord_pos (List.mem_filter.mp hr).1))
  have hb := rs_parts (H.ordList L a) (H.rootFlag d M L a j S) Branch.p
  rw [ordinary_sum] at hb
  exact (show ∀ x y z w : Rat, x≤y → w=z+y → x≤w-z by intros;grind) _ _ _ _ hh hb

omit t in
theorem principal_sum (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (j : Nat) (S : Choice I) (p : Branch I.n → Rise I.n → Rat) :
    rs (H.principals d M L a j S) (fun r => rs (H.inbox d M L a j S r) (p r)) =
      rs (H.ordList L a) (fun r => rs (H.inbox d M L a j S r) (p r)) := by
  rw [principals,rs_filter]
  apply rs_congr
  intro r _
  cases hx : H.inbox d M L a j S r <;> simp

theorem task_count (j : Nat) :
    rs (H.principals d M L a j S) (fun r => rs (H.tasks d M L a j S r) Branch.p) =
    2*rs (H.farPosts d M L a j S) (H.stopPrice d M L a j S) := by
  simp only [tasks,rs_flat]
  rw [principal_sum H d M L a j S (fun _ o => rs (H.stops d M L a j S o) Branch.p)]
  exact t.twice_requested (t.far_family j).incl _

omit t in
theorem mate_sum (ho : o ∈ H.keptPosts d M L a j S) (p : Branch I.n → Rat) :
    rs (H.servers d M L a j o) (fun r => p (H.mate d M L a j o r)) =
    rs (H.servers d M L a j o) p := by
  have hv := retained_main ho
  rw [servers,rs_cons,rs_cons,rs_cons,rs_cons,partner_mate hv,partner_mate (partner_swap hv)]
  simp only [rs_nil,Rat.add_zero]
  exact Rat.add_comm _ _

include h hi in
theorem total_usage (hj : j ∈ levels) (p : Branch I.n → Rat) (hn : Nonnegative (H.ordList L a) p) :
    rs (H.principals d M L a j S) (fun r => rs (H.team d M L a j S r) p) ≤
      4*rs (H.ordList L a) p := by
  have hu := rs_included (t.principal_simple j) (fun _ hr => (List.mem_filter.mp hr).1) hn
  have hd := t.far_family j
  simp only [team,rs_cons,rs_map,rs_add]
  rw [principal_sum H d M L a j S (fun r o => p (H.mate d M L a j o r))]
  unfold inbox
  rw [t.mail_sum hd.incl (fun r o => p (H.mate d M L a j o r)),
    rs_congr (xs:=H.farPosts d M L a j S) (fun o ho => mate_sum (hd.incl o ho) p)]
  exact (show ∀ x y z : Rat, x≤z → y≤2*z → 0≤z → x+y≤4*z by intros;grind)
    _ _ _ hu (t.service_cost h hi hj hd hn) (rs_nonneg hn)

end Sampled
end ConstrainedForest.Instance.TrailSystem
