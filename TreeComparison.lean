import OrdinaryEdges
/-! The price of an arbitrary complementary purchase can be compared on the same sampled tree. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def Compared (C F : Rat) (G : Graph I.Vertex) :=
  Supported (verts H.P) G → (∀ X, Stable G X → H.need X=false) → F ≤ C+rs G (H.roadFee d)
def baseGap (C F : Rat) := C+H.sampleBill d L a S-F
def colorGraph (G : Graph I.Vertex) (Q : Book I.n) :=
  G ++ Restore.byColor (verts H.P) (H.sampleTree d M L a S) G (Q.map (repEdge M S))
    H.need_local.toProper (H.face d) (H.treeFee d)
def twinZeros :=
  Restore.remaining (H.sampleTree d M L a S)
    ((H.sampleTree d M L a S).filter fun i =>
      !(H.need (shore (verts H.P) (H.sampleTree d M L a S) i)))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

namespace Sampled
variable (t : H.Sampled d M L a W S)
include t

variable {G D R : Graph I.Vertex} {k₀ : Nat} {Q : Book I.n}

theorem tree_nn (hd : Nonneg H.P d) :
    Nonnegative (H.sampleTree d M L a S) (H.treeFee d) := by
  intro i hi
  obtain ⟨hx,hy⟩ := t.tree.support _ hi
  exact H.nonnegative_tree d i (hd _ _ (mem_verts.mp hx) (mem_verts.mp hy))

theorem edge_subset (hi : InSet (H.ordList L a) Q) :
    InSet (H.sampleTree d M L a S) (Q.map (repEdge M S)) := by
  intro i he
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  exact t.rep_mem (hi _ hq)

theorem edge_simple (hi : Subfamily (H.ordList L a) Q) :
    Subfamily (H.sampleTree d M L a S) (Q.map (repEdge M S)) := by
  refine ⟨List.pairwise_map.mpr ?_,t.edge_subset hi.incl⟩
  apply hi.unique.imp_of_mem
  intro q r hq hr he hg
  exact he (t.rep_inj (hi.incl _ hq) (hi.incl _ hr) hg)

theorem face_on (hi : InSet (H.ordList L a) Q) (he : i ∈ Q.map (repEdge M S)) :
    0 < H.face d i ∧ H.face d i ≤ H.treeFee d i := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
  have ha := hi _ hq
  have hp : 0 < H.face d (repEdge M S q) := by
    rw [t.rep_price ha]
    exact (t.prepared.plan.legal (ordinary_iff.mp ha).1).2.2
  refine ⟨hp,?_⟩
  rw [treeFee,if_neg (Rat.ne_of_gt hp)]
  split <;> grind

theorem face_sum (hi : InSet (H.ordList L a) Q) :
    rs (Q.map (repEdge M S)) (H.face d) = rs Q Branch.p := by
  rw [rs_map]
  exact rs_congr fun _ hq => t.rep_price (hi _ hq)

theorem floor (ht : H.TrailBound d) (hc : H.Compared d C F (H.sampleTree d M L a S)) :
    0 ≤ H.baseGap d L a S C F := by
  have hu := hc t.tree.support fun _ hx => H.need_local.zero (t.tree.connected _ hx)
  have hh := Rat.le_trans (rs_mono (xs:=H.sampleTree d M L a S)
    (fun _ _ => H.cheap_road d _)) (t.tree_bound ht)
  unfold baseGap
  grind
end Sampled
end ConstrainedForest.Instance.TrailSystem
