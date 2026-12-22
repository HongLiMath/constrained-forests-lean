import PortFloor
/-! No stopped edge splits a smaller nonempty block. This statement even holds before checking the sampled exterior attachments. -/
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

theorem intact_edge (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hd : o' ∈ H.posts d M L a j S) (hs : sub o'.child o.child) (hn : o'≠o)
    (hq : q ∈ H.stops d M L a j S o) : ¬sub q.top o'.child := by
  intro ha
  have he := (stops_iff.mp hq).1
  have hx := (redirect_iff.mp (stops_iff.mp hq).2.2.1).2.1
  have hl := t.post_port_floor h hi hj hd he ha (le_lt (t.aug_mono h hs) hx)
    (!(H.splitLabel d M L a S q (repEdge M S o'.parent).1))
  have hu := le_lt (t.aug_mono h (t.nested_parent ho hd hs hn)) hx
  rw [t.binary_step h he (post_ord hd) (post_kid hd) ha rfl] at hu
  exact (show ∀ a b x : Rat, x < b → a+b < x → 0 ≤ a → False by intros;grind)
    _ _ _ hl hu (t.aug_nn h he ha)

theorem intact_label (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hd : o' ∈ H.posts d M L a j S) (hs : sub o'.child o.child) (hn : o'≠o)
    (hq : q ∈ H.stops d M L a j S o) :
    Constant (verts o'.child) (H.splitLabel d M L a S q) :=
  t.away_constant (stops_iff.mp hq).1 (post_bright hd).block (t.intact_edge h hi hj ho hd hs hn hq)

theorem inside_partner (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hd : o' ∈ H.posts d M L a j S) (hs : sub o'.child o.child) (hn : o'≠o)
    (hp : H.Partners d M L a j o' r v) (hl : H.spread d M L a j o=false) : sub r.top o.child := by
  have hu := t.pair_support h hi hj hd hp
  by_cases hh : r=o.parent
  · subst r
    exact False.elim (Rat.not_le.mpr (t.nesting h hi hj ho hd
      ⟨hl,.inl ⟨rfl,rfl⟩⟩ hs hn) hu.large)
  by_cases he : r=H.lead d M L a j o
  · subst r
    exact False.elim (Rat.not_le.mpr (t.nesting h hi hj ho hd
      ⟨hl,.inr ⟨rfl,rfl⟩⟩ hs hn) hu.large)
  apply Classical.byContradiction
  intro hx
  have ha := t.upstream_of_external (post_bright ho).block hu.source hx
  have hv := Rat.le_trans (ha.inclusion h hs (sub_refl _))
    (t.third_capacity h hi ho (main_source hl) hu.source hh he)
  exact (show ∀ x a b : Rat, 1-a ≤ x → x ≤ a+2*b → 10000*a ≤ 1 →
    1000000000*b ≤ 1 → False by intros;grind) _ _ _ hu.large hv (tau_tiny _) (up_tiny (by decide))
#print axioms intact_edge
#print axioms inside_partner

end Sampled
end ConstrainedForest.Instance.TrailSystem
