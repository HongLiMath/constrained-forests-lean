import ZeroCredit
/-! The residual capacity after accounting for the two designated sources. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def competitors := without (without (H.seniors L a o.child) o.parent) (H.lead d M L a j o)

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

omit t in
theorem competitor_iff : r ∈ H.competitors d M L a j o ↔
    r ∈ H.seniors L a o.child ∧ r≠o.parent ∧ r≠H.lead d M L a j o := by
  rw [competitors,mem_without,mem_without,and_assoc]

omit t in
theorem regular_lead (he : H.exceptionAt d M L a j o=false) :
    H.lead d M L a j o ∈ H.ordList L a :=
  ordinary_iff.mpr ⟨(heavy_iff.mp (main_source (regular_iff.mp he).1)).1,(regular_iff.mp he).2.1⟩

theorem senior_pos (ha : IsBlock H.P (H.sourceBook L a) A) (hr : r ∈ H.sourceBook L a)
    (hp : 0 < H.sourceCut d M r A) : r ∈ H.seniors L a A := by
  have hn := (t.upstream_of_pos ha hr hp).1
  refine senior_iff.mpr ⟨hr,superior_iff.mpr ⟨?_,hn⟩⟩
  rcases t.joined.block_order (t.joined.is_block hr) ha with hs|hs|hs
  · contradiction
  · exact hs
  obtain ⟨e,he,hx⟩ := exists_link hp
  have hu := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (List.mem_filter.mp he).2).1)
  rw [Link.across,up_disj hs _ hu.1,up_disj hs _ hu.2] at hx
  contradiction

theorem lead_senior (ho : o ∈ rises (H.sourceBook L a)) (hd : H.spread d M L a j o=false) :
    H.lead d M L a j o ∈ H.seniors L a o.child := by
  obtain ⟨hr,_,hm⟩ := heavy_iff.mp (main_source hd)
  exact t.senior_pos (Layout.child_block ho) hr (lt_le (heavy_pos j) hm)

theorem parent_senior (ho : o ∈ rises (H.sourceBook L a)) :
    o.parent ∈ H.seniors L a o.child := by
  obtain ⟨hr,ha⟩ := rises_iff.mp ho
  have hl := (t.joined.member _ hr).2.1
  exact senior_iff.mpr ⟨hr,superior_iff.mpr ⟨hl.below _ ha,fun hs => hl.strict_child ha
    (BSet.ext fun x => ⟨hl.below _ ha x,hs x⟩)⟩⟩

include h hi in
theorem residual_hits (ho : o ∈ H.posts d M L a j S) (hd : H.spread d M L a j o=false) :
    rs (H.competitors d M L a j o) (fun r => H.sourceCut d M r o.child) ≤
      tauAt j+2*uPower 90 := by
  have hx := (post_iff.mp ho).1
  have hv := t.senior_simple o.child
  have he := t.senior_capacity h (Layout.child_block hx) (sub_refl _)
  rw [arrives_all,←rs_omit hv (t.parent_senior hx),←rs_omit (V:=without (H.seniors L a o.child) o.parent) (hv.filter _)
    (mem_without.mpr ⟨t.lead_senior hx hd,lead_apart hd⟩)] at he
  have hp := post_ord ho
  rw [port_all (t.ord_legal hp) (t.ord_len hp) (post_kid ho)] at he
  exact (show ∀ x l p z b u : Rat, x+l+p ≤ z → z ≤ 2+u → 1-u ≤ p → 1-b ≤ l →
    x ≤ b+2*u by intros;grind) _ _ _ _ _ _ he (t.post_bar h hi ho)
    (t.rep_mass h hp).1 (heavy_iff.mp (main_source hd)).2.2

end Sampled
end ConstrainedForest.Instance.TrailSystem
