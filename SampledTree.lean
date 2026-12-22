import ConnectorEnd
/-! A deterministic local outcome from each supported source gives a single spanning tree. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def localEdges (q : Branch I.n) := (S q).map (graphEnd (ends M))
def sampleTree := frame (H.coarseBott d) H.P (H.sourceBook L a) (localEdges M S)
structure Sampled (W : Rat) (S : Choice I) : Prop where
  prepared : H.Prepared d M L a W
  chosen : ∀ q ∈ H.sourceBook L a, (ends M).candidate q.top q.classes (H.localList d M q) (S q)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

theorem Prepared.sampled (g : H.Prepared d M L a W) (h : H.Arena d M s)
    (hi : H.InitialBounds d M s W C F T) (hn : ConvexRecovery N)
    (hs : ∀ q ∈ H.sourceBook L a, ∃ i ∈ H.sourceLaw d M L a N q, S q=i.val) :
    H.Sampled d M L a W S := by
  refine ⟨g,?_⟩
  intro q hq
  obtain ⟨i,hi',he⟩ := hs q hq
  rw [he]
  exact (g.source_packed h hi hn hq).trees i hi'

namespace Sampled
variable (t : H.Sampled d M L a W S)
include t

theorem connector (hq : q ∈ H.sourceBook L a) : Connector q (localEdges M S q) := by
  obtain ⟨_,hs,he⟩ := t.chosen q hq
  have hl := (t.prepared.plan.legal hq).2.1
  apply to_connector hl he
  intro i hi
  have hv := (List.mem_filter.mp (hs i hi)).2
  obtain ⟨h1,h2,_⟩ := end_info M hl hv
  rw [← h1,← h2]
  exact hv

theorem tree : FG.Tree (verts H.P) (H.sampleTree d M L a S) :=
  t.prepared.plan.regional_layout.frame_tree
    (fun _ hq => t.prepared.plan.pass.after.survivor
      (t.prepared.plan.regional_layout.member _ hq).2.2) (fun _ hq => t.connector hq)

omit t in
theorem local_mem (hq : q ∈ H.sourceBook L a) (he : e ∈ S q) :
    graphEnd (ends M) e ∈ H.sampleTree d M L a S :=
  frame_has (F:=localEdges M S) hq (List.mem_map.mpr ⟨e,he,rfl⟩) _ _

theorem one (hq : q ∈ H.sourceBook L a) (ha : sourceFlag L a q.top=true) :
    ∃ e, S q=[e] := by
  have ht := (t.connector hq).size
  rw [localEdges,List.length_map,t.prepared.source_binary hq ha] at ht
  apply List.length_eq_one_iff.mp
  apply rat_card_eq
  rw [Rat.natCast_ofNat]
  grind

#print axioms tree
end Sampled
end ConstrainedForest.Instance.TrailSystem
