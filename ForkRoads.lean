import ForkData
/-! A physical star realizes the primary edge and both within-block pairs. Every abstract crossing touches a charged endpoint. -/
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
include t h

omit t h in
theorem fork_exposure (he : i ∈ tentative [r] (g.propose r)) :
    i.1 ∈ g.ports ∧ i.2 ∈ g.ports := by
  simp only [tentative,Fork.propose,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> simp [Fork.ports]

omit t h in
theorem fork_join (r : Branch I.n) (hs : Stable g.roads X) : Stable (tentative [r] (g.propose r)) X := by
  intro i hi
  have hu (x : I.Vertex) (hx : x ∈ g.ports) : X g.hub=X x :=
    hs _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hh := fork_exposure hi
  exact (hu _ hh.1).symm.trans (hu _ hh.2)

omit t h in
theorem fork_cost (g : Fork I) (d : Table I.n) : rs g.roads (actualFee d)=g.bill d := by
  simp only [Fork.roads,Fork.ports,rs_map,rs_cons,rs_nil,actualFee,Fork.bill,Rat.add_zero,Rat.add_assoc]

theorem fork_contact (hr : r ∈ H.ordList L a) (hs : QuietChild r X)
    (hu : betaAt j≤(H.shipments d M r D₀).total) :
    betaAt j*(H.forkRule d M r D₀).event (contactAt [r] X) ≤ H.sourceCut d M r X := by
  obtain ⟨U,hU,hx⟩ := t.quota_side hr hs
  rw [←hU,Law.event,forkRule,mean_push]
  apply GreedyPort.event (F:=Fork.ports) (portQuota_nn h r) (fun z _ => fork_live z)
    (beta_pos j) hu (fun g => contactAt [r] X (g.propose r))
  intro g _ hg
  obtain ⟨i,hi,hc⟩ := List.any_eq_true.mp hg
  have hm := fork_exposure hi
  rcases hx _ hc with ha|ha
  · exact ⟨_,mem_verts.mpr ha,hm.1⟩
  exact ⟨_,mem_verts.mpr ha,hm.2⟩

omit t in
theorem fork_valid (hu : betaAt j≤(H.shipments d M r D₀).total) :
    (H.forkLaw d M r D₀).Valid :=
  GreedyPort.valid (portQuota_nn h r) (fun z _ => fork_live z) (lt_le (beta_pos j) hu)

end Sampled
end ConstrainedForest.Instance.TrailSystem
