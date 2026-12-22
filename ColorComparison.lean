import TreeComparison
/-! An actual deletion trial bounds the total price at a prefix-color class. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

namespace Sampled
variable (t : H.Sampled d M L a W S)
include t

variable {G D R : Graph I.Vertex} {k₀ : Nat} {Q : Book I.n}

omit t in
theorem color_arithmetic {p x y z a b c f : Rat} (hn : 0 ≤ z)
    (h : f ≤ c+(a+x)) (ht : y ≤ b) (hs : 3*z*x+p ≤ 3*z*y) :
    p ≤ 3*z*(c+b-f+a) := by
  have := Rat.mul_le_mul_of_nonneg_left h hn
  have := Rat.mul_le_mul_of_nonneg_left ht hn
  grind

set_option maxHeartbeats 600000 in
theorem save_color (hd : Nonneg H.P d) (ht : H.TrailBound d)
    (hc : H.Compared d C F (H.colorGraph d M L a S G Q))
    (hi : Subfamily (H.ordList L a) Q) (hg : Supported (verts H.P) G)
    (hh : ∀ q ∈ Q, ∃ e ∈ G, straddles (shore (verts H.P)
      (H.sampleTree d M L a S) (repEdge M S q)) e=true)
    (hf : AtMost (verts H.P) (H.sampleTree d M L a S) G (Q.map (repEdge M S)) H.need k₀) :
    rs Q Branch.p ≤ 3*(k₀:Rat)*(H.baseGap d L a S C F+rs G (H.roadFee d)) := by
  have hu := t.edge_simple hi
  have hp : FG.Palette (verts H.P) (H.sampleTree d M L a S) G (Q.map (repEdge M S)) H.need k₀ := by
    refine ⟨t.tree,hg,H.need_local,hu.incl,?_,hf⟩
    intro i he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact hh _ hq
  obtain ⟨h1,h2,h3⟩ := Restore.delete_color H.need_local.toProper hp hu.unique
    (fun i he => Rat.le_of_lt (t.face_on hi.incl he).1) (t.tree_nn hd)
    (fun i he => (t.face_on hi.incl he).2)
  have hv := hc (hg.append (t.tree.support.mono h1)) (fun X hX =>
    h2 X (fun e he => hX e (List.mem_append_left _ he)) (fun e he => hX e (List.mem_append_right _ he)))
  rw [colorGraph,rs_append] at hv
  rw [t.face_sum hi.incl] at h3
  exact color_arithmetic Rat.natCast_nonneg
    (Rat.le_trans hv (price_add Rat.le_refl (price_add Rat.le_refl (rs_mono fun _ _ => H.cheap_road d _))))
    (t.tree_bound ht) h3
#print axioms save_color

end Sampled
end ConstrainedForest.Instance.TrailSystem
