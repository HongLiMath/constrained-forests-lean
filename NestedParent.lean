import NestedCapacity
/-! An inner parent is internal to the larger block. At most one further unit reaches the inner block directly. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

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

omit h hi in
theorem nested_parent (ho : o ∈ H.posts d M L a j S) (hd : o' ∈ H.posts d M L a j S)
    (hs : sub o'.child o.child) (hn : o'≠o) : sub o'.parent.top o.child := by
  obtain ⟨hq,q,hm⟩ := post_iff.mp hd
  obtain ⟨hv,ha⟩ := rises_iff.mp (post_iff.mp ho).1
  have hc := ordinary_iff.mp (stops_iff.mp hm).1
  have he := stop_rise hq hm
  have hf : o ∈ ascent (H.sourceBook L a) q := ascent_iff.mpr
    ⟨hv,ha,sub_trans (stops_iff.mp hm).2.1 hs⟩
  rcases t.joined.ascent_order hc.1 he hf with h1|h1|h1
  · contradiction
  · exact h1
  · have hh := sub_trans (t.joined.step_sub (post_iff.mp ho).1) h1
    exact False.elim (hn (t.joined.step_same hq (post_iff.mp ho).1
      (BSet.ext fun _ => ⟨hs _,hh _⟩)))

theorem nested_incoming (ho : o ∈ H.posts d M L a j S) (hd : o' ∈ H.posts d M L a j S)
    (hs : sub o'.child o.child) (hn : o'≠o) :
    H.arrival d M o.child o'.child ≤ 1+2*uPower 90 := by
  have hp := post_ord hd
  have he := h.internal_parent (t.nested_parent ho hd hs hn) hs
  rw [port_all (t.ord_legal hp) (t.ord_len hp) (post_kid hd)] at he
  exact (show ∀ x y b u : Rat, x+y ≤ b → 1-u ≤ x → b ≤ 2+u → y ≤ 1+2*u by intros;grind)
    _ _ _ _ he (t.rep_mass h hp).1 (t.post_bar h hi hd)

theorem supporter_cap (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hp : H.Partners d M L a j o r v) :
    H.sourceCut d M r o.child ≤ 1+tauAt j+uPower 90 := by
  have hr := t.pair_support h hi hj ho hp
  have hv := t.pair_support h hi hj ho (partner_swap hp)
  have he := t.outside_two h hr.source hv.source (partner_apart hp) hr.above hv.above (sub_refl _)
  rw [arrives_all] at he
  exact (show ∀ x y a b u : Rat, x+y ≤ a → a ≤ 2+u → 1-b ≤ y → x ≤ 1+b+u by intros;grind)
    _ _ _ _ _ he (t.post_bar h hi ho) hv.large

end Sampled
end ConstrainedForest.Instance.TrailSystem
