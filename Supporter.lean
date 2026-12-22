import Dominant
/-! Both principal sources serve every side of every stopped edge, including the two extremal sides. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

structure Supporter (r : Branch I.n) : Prop where
  source : r ∈ H.sourceBook L a
  above : Upstream r o.child
  large : 1-tauAt j ≤ H.sourceCut d M r o.child
  serves : ∀ q ∈ H.stops d M L a j S o, ∀ b,
    etaAt j ≤ 2*H.sourceCut d M r (wing o.child (H.splitLabel d M L a S q) b)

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
theorem parent_serves (hq : q ∈ H.stops d M L a j S o) (b : Bool) :
    etaAt j ≤ H.sourceCut d M o.parent (wing o.child (H.splitLabel d M L a S q) b) :=
  Rat.le_trans (redirect_iff.mp (stops_iff.mp hq).2.2.1).2.2 (smaller_port b)

omit hi in
theorem parent_supply (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S) :
    H.Supporter d M L a j S o o.parent := by
  have hp := post_ord ho
  refine ⟨(ordinary_iff.mp hp).1,upstream_child (post_kid ho),?_,?_⟩
  · rw [port_all (t.ord_legal hp) (t.ord_len hp) (post_kid ho)]
    exact (show ∀ x u b : Rat, 0 < b → 1000000000*u ≤ b → 1-u ≤ x → 1-4*b ≤ x by
      intros;grind) _ _ _ (beta_pos j) (sub_unit hj) (t.rep_mass h hp).1
  intro q hq b
  exact (show ∀ x y : Rat, 0 < x → x ≤ y → x ≤ 2*y by intros;grind) _ _ (eta_pos j)
    (parent_serves hq b)

theorem strong_supply (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hr : r ∈ H.strongSources d M L a j o) : H.Supporter d M L a j S o r := by
  obtain ⟨hs,hn,he⟩ := heavy_iff.mp hr
  have hu := (t.upstream_of_pos (post_bright ho).block hs (lt_le (heavy_pos j) he)).2
  refine ⟨hs,hu,he,?_⟩
  intro q hq b
  let X := H.splitLabel d M L a S q
  have h1 := t.outside_two h hs (ordinary_iff.mp (post_ord ho)).1 hn hu
    (upstream_child (post_kid ho)) (wing_sub o.child X (!b))
  have h2 := ((post_bright ho).line t h).light _ hq
  have h3 := (t.wings h hi h2.1 (post_bright ho).block h2.2.1 (!b) h2.2.2).2.1
  have h4 := hu.split (H:=H) (d:=d) (M:=M) (wing_sub o.child X b)
    (wing_sub o.child X (!b)) (wing_disj _ _ _)
  rw [wing_union] at h4
  exact (show ∀ x y u v a t e z g : Rat, 1-t ≤ x → x=y+u → u+v ≤ a → a ≤ 1+z+2*g →
    e ≤ v → 10*(z+t+10*g)<e → 0 ≤ g → 0 < z → 0 < t → e ≤ 2*y by intros;grind)
    _ _ _ _ _ _ _ _ _ he h4 h1 h3 (parent_serves hq (!b))
    (TrailSystem.trace_room hj) (up_nn _) (beta_pos j) (tau_pos j)

theorem lead_supply (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hd : H.spread d M L a j o=false) :
    H.Supporter d M L a j S o (H.lead d M L a j o) := t.strong_supply h hi hj ho (main_source hd)

end Sampled
end ConstrainedForest.Instance.TrailSystem
