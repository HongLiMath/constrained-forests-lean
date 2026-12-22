import SharedLeader
/-! The nesting lemma. No source in a principal pair can also give a full unit to a strict inner block. -/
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

theorem nesting (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hd : o' ∈ H.posts d M L a j S) (hp : H.Partners d M L a j o r v)
    (hs : sub o'.child o.child) (hn : o'≠o) :
    H.sourceCut d M r o'.child < 1-tauAt j := by
  apply Rat.not_le.mp
  intro hc
  have hr := t.pair_support h hi hj ho hp
  have hv := t.pair_support h hi hj ho (partner_swap hp)
  have h1 := t.outside_two h hr.source hv.source (partner_apart hp) hr.above hv.above hs
  have h2 := t.nested_incoming h hi ho hd hs hn
  have h3 := (show ∀ x y z a u : Rat, x+y ≤ z → z ≤ 1+2*u → 1-a ≤ x → 0 < a →
    y ≤ 2*a+2*u by intros;grind) _ _ _ _ _ h1 h2 hc (tau_pos j)
  have h4 := (show ∀ x y z a : Rat, x+y ≤ z → 1-a ≤ x → 0 ≤ y → 1-a ≤ z by intros;grind)
    _ _ _ _ h1 hc (h.source_nonneg _ _)
  obtain ⟨q,hq⟩ := (post_iff.mp ho).2
  obtain ⟨b,hb⟩ := t.remnant_flat h ho hs hq
    (t.forced_inner h hi hj ho hd hp hs hc hq) (t.remnant_degree h hi ho hd hs h4)
  exact side_not_small hj hv hq h hb hs h3

theorem blocks_separate (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hd : o' ∈ H.posts d M L a j S) (hp : H.Partners d M L a j o r v)
    (hp' : H.Partners d M L a j o' r r') (hn : o'≠o) : disj o.child o'.child := by
  rcases t.joined.block_order (post_bright ho).block (post_bright hd).block with hs|hs|hs
  · exact False.elim (Rat.not_le.mpr (t.nesting h hi hj hd ho hp' hs (Ne.symm hn))
      (t.pair_support h hi hj ho hp).large)
  · exact False.elim (Rat.not_le.mpr (t.nesting h hi hj ho hd hp hs hn)
      (t.pair_support h hi hj hd hp').large)
  exact hs

#print axioms nesting
#print axioms blocks_separate

end Sampled
end ConstrainedForest.Instance.TrailSystem
