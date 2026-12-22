import RemoteMate
/-! The principal and its distinct partners use at most three groups, none of which is a claimed deletion. -/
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
include t h hi

omit t h hi in
theorem team_head (r : Branch I.n) : r ∈ H.team d M L a j S r := List.mem_cons_self
omit t h hi in
theorem team_mate (ho : o ∈ H.inbox d M L a j S r) :
    H.mate d M L a j o r ∈ H.team d M L a j S r :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨o,ho,rfl⟩)

omit t h hi in
theorem team_server (ho : o ∈ H.inbox d M L a j S r) (hv : v ∈ H.servers d M L a j o) :
    v ∈ H.team d M L a j S r := by
  rcases List.mem_cons.mp (((server_pair (in_kept ho) (in_partner ho)).2 v).mp hv) with he|he
  · rw [he];exact team_head r
  rw [List.mem_singleton.mp he]
  exact team_mate ho

omit t h hi in
theorem team_member (hr : r ∈ H.principals d M L a j S) :
    InSet (H.ordList L a) (H.team d M L a j S r) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hm
  · exact (List.mem_filter.mp hr).1
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hm
  exact (serving_ord (in_kept ho) (partner_swap (in_partner ho))).1

theorem team_short (hj : j ∈ levels) (r : Branch I.n) : (H.team d M L a j S r).length≤3 := by
  rw [team,List.length_cons,List.length_map]
  exact Nat.succ_le_succ (t.inbox_length h hi hj r)

theorem team_simple (hj : j ∈ levels) (r : Branch I.n) : (H.team d M L a j S r).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro hv
    obtain ⟨o,ho,he⟩ := List.mem_map.mp hv
    exact partner_apart (in_partner ho) he.symm
  apply List.pairwise_map.mpr
  apply (t.inbox_simple r j).imp_of_mem
  intro o o' ho hd hn he
  exact hn (t.mate_injective h hi hj ho hd he)

theorem task_apart (hj : j ∈ levels) (ho : o ∈ H.inbox d M L a j S r)
    (hq : q ∈ H.stops d M L a j S o) : q ∉ H.team d M L a j S r := by
  intro hv
  have he := t.server_no_stop (in_kept ho) hq
  rcases List.mem_cons.mp hv with rfl|hv
  · exact he (partner_member (in_partner ho))
  obtain ⟨o',hd,rfl⟩ := List.mem_map.mp hv
  by_cases hn : o=o'
  · subst o';exact he (partner_member (partner_swap (in_partner ho)))
  have hx := t.inbox_apart h hi hj ho hd hn
  have hz := (stops_iff.mp hq).2.1
  have hy := t.rep_nodes (stops_iff.mp hq).1
  have hh := t.serving_cross (in_kept hd) (partner_swap (in_partner hd))
  exact straddles_eq.mp hh ((hx _ (hz _ hy.1)).trans (hx _ (hz _ hy.2)).symm)

end Sampled
end ConstrainedForest.Instance.TrailSystem
