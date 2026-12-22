import CrossingFloor
/-! The non-diffuse blocks served by a source. A fixed endpoint can enter at most one of them. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def clients (r : Branch I.n) := (H.posts d M L a j S).filter fun w =>
  !H.spread d M L a j w && (decide (r=w.parent) || decide (r=H.lead d M L a j w))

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
theorem client_iff : o ∈ H.clients d M L a j S r ↔ o ∈ H.posts d M L a j S ∧
    ∃ v, H.Partners d M L a j o r v := by
  simp only [clients,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,
    decide_eq_true_iff,Partners]
  constructor
  · rintro ⟨ho,hm,hp|hp⟩
    · exact ⟨ho,_,hm,.inl ⟨hp,rfl⟩⟩
    · exact ⟨ho,_,hm,.inr ⟨rfl,hp⟩⟩
  · rintro ⟨ho,_,hm,⟨hp,_⟩|⟨_,hp⟩⟩
    · exact ⟨ho,hm,.inl hp⟩
    · exact ⟨ho,hm,.inr hp⟩

omit h hi in
theorem clients_simple (j : Nat) (r : Branch I.n) : (H.clients d M L a j S r).Nodup :=
  (t.posts_simple j).filter _

theorem client_supply (hj : j ∈ levels) (ho : o ∈ H.clients d M L a j S r) :
    H.Supporter d M L a j S o r := by
  obtain ⟨hm,_,hp⟩ := client_iff.mp ho
  exact t.pair_support h hi hj hm hp

theorem clients_disjoint (hj : j ∈ levels) (ho : o ∈ H.clients d M L a j S r)
    (hd : o' ∈ H.clients d M L a j S r) (hn : o'≠o) : disj o.child o'.child := by
  obtain ⟨hm,_,hp⟩ := client_iff.mp ho
  obtain ⟨hl,_,hq⟩ := client_iff.mp hd
  exact t.blocks_separate h hi hj hm hl hp hq hn

theorem client_endpoint (hj : j ∈ levels) (r : Branch I.n) (p : Node I.n) :
    rs (H.clients d M L a j S r) (fun o => ind (up o.child p)) ≤ 1 := by
  by_cases hx : ∃ o ∈ H.clients d M L a j S r, up o.child p=true
  · obtain ⟨o,ho,he⟩ := hx
    rw [rs_single (t.clients_simple j r) ho]
    · exact ind_le _
    intro v hv hn
    rw [up_disj (t.clients_disjoint h hi hj ho hv hn) p he]
    rfl
  have he : ∀ o ∈ H.clients d M L a j S r, ind (up o.child p)=0 := by
    intro o ho
    rw [Bool.eq_false_iff.mpr (show up o.child p ≠ true from fun he => hx ⟨o,ho,he⟩)]
    rfl
  rw [rs_eq_zero he]
  decide +kernel

theorem client_link (hj : j ∈ levels) (r : Branch I.n) (e : Link I) :
    rs (H.clients d M L a j S r) (fun o => ind (e.across o.child)) ≤ 2 := by
  apply Rat.le_trans _ (Rat.le_trans (price_add (t.client_endpoint h hi hj r e.src)
    (t.client_endpoint h hi hj r e.dst)) (by decide +kernel))
  rw [←rs_add]
  apply rs_mono
  intro o _
  unfold Link.across
  cases up o.child e.src <;> cases up o.child e.dst <;> decide +kernel

end Sampled
end ConstrainedForest.Instance.TrailSystem
