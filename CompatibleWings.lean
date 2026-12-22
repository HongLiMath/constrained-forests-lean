import PortMass
/-! Compatibility of all restricted tree splits. Specifying a common exterior point makes them laminar. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

theorem inner_bridge (ha : IsBlock H.P (H.sourceBook L a) A)
    (hq : q ∈ H.ordList L a) (hs : sub q.top A) :
    FG.Bridge (withinTree (H.coarseBott d) (H.sourceBook L a) (localEdges M S) A)
      (repEdge M S q) (H.splitLabel d M L a S q) :=
  (t.tree.fundamental (t.rep_mem hq)).restrictTo (t.joined.under ha)
    (t.joined.induced ha (t.rep_mem hq) (hs _ (t.rep_nodes hq).1) (hs _ (t.rep_nodes hq).2))

omit t in
theorem away_wing (hx : A x=true) (he : wing A X b x=false) :
    rooted (verts A) x X = wing A X b := by
  apply BSet.ext
  intro y
  rw [rooted_true,wing_iff,mem_verts]
  have hn : X x≠b := by simpa [wing,hx] using he
  cases b <;> cases hx' : X x <;> grind

theorem compatible (ha : IsBlock H.P (H.sourceBook L a) A)
    (hq : q ∈ H.ordList L a) (hs : sub q.top A) (hr : r ∈ H.ordList L a) (ht : sub r.top A)
    (b c : Bool) :
    let U := wing A (H.splitLabel d M L a S q) b
    let V := wing A (H.splitLabel d M L a S r) c
    sub U V ∨ sub V U ∨ disj U V ∨ cup U V=A := by
  let U := wing A (H.splitLabel d M L a S q) b
  let V := wing A (H.splitLabel d M L a S r) c
  by_cases hw : ∃ x, A x=true ∧ U x=false ∧ V x=false
  · obtain ⟨x,hx,hu,hv⟩ := hw
    have hg := t.joined.within ha
    have h1 := (t.inner_bridge ha hq hs).root hg.support x
    have h2 := (t.inner_bridge ha hr ht).root hg.support x
    rw [away_wing hx hu] at h1
    rw [away_wing hx hv] at h2
    exact (h1.laminar h2 hg.connected hg.support (mem_verts.mpr hx) hu hv
      (fun _ hh => mem_verts.mpr (wing_sub _ _ _ _ hh))
      (fun _ hh => mem_verts.mpr (wing_sub _ _ _ _ hh))).imp_right
      (Or.imp_right Or.inl)
  · refine .inr (.inr (.inr (BSet.ext fun i => ⟨?_,?_⟩)))
    · intro he
      exact (Bool.or_eq_true _ _ |>.mp he).elim (wing_sub _ _ _ i) (wing_sub _ _ _ i)
    · intro he
      change (U i || V i)=true
      have := fun hu hv => hw ⟨i,he,hu,hv⟩
      grind

end Sampled
end ConstrainedForest.Instance.TrailSystem
