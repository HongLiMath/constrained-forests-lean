import ColorComparison
/-! The single zero-cut trial pays all ordinary edges with zero fundamental demand. -/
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

theorem save_zeros (hd : Nonneg H.P d) (ht : H.TrailBound d)
    (hc : H.Compared d C F (H.twinZeros d M L a S))
    (hi : Subfamily (H.ordList L a) Q)
    (hz : ∀ q ∈ Q, H.need (shore (verts H.P) (H.sampleTree d M L a S) (repEdge M S q))=false) :
    rs Q Branch.p ≤ H.baseGap d L a S C F := by
  have hu := t.edge_simple hi
  obtain ⟨h1,h2,h3⟩ := Restore.delete_zeros t.tree H.need_local (t.tree_nn hd)
  have hv := hc (t.tree.support.mono h1) h2
  have hm : InSet ((H.sampleTree d M L a S).filter fun i =>
      !(H.need (shore (verts H.P) (H.sampleTree d M L a S) i))) (Q.map (repEdge M S)) := by
    intro i he
    refine List.mem_filter.mpr ⟨hu.incl _ he,?_⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    simp [hz _ hq]
  have hw := rs_included hu.unique hm (f:=H.treeFee d)
    (fun _ he => t.tree_nn hd _ (List.mem_filter.mp he).1)
  have hy := Rat.le_trans (rs_mono (fun i he => (t.face_on hi.incl he).2)) hw
  rw [t.face_sum hi.incl] at hy
  have hr := rs_mono (xs:=H.twinZeros d M L a S) (fun i _ => H.cheap_road d i)
  have hx := Rat.le_trans h3 (t.tree_bound ht)
  unfold twinZeros at hv hr
  unfold baseGap
  grind
#print axioms save_zeros

end Sampled
end ConstrainedForest.Instance.TrailSystem
