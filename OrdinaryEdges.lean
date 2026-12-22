import GraphTrials
/-! Ordinary groups and their actual representative tree edges, with identical price sums. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def repEdge (q : Branch I.n) := (localEdges M S q).headD (M.root,M.root)
def ordList := (H.sourceBook L a).filter (fun q => sourceFlag L a q.top)
def ordEdges := (H.ordList L a).map (repEdge M S)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

namespace Sampled
variable (t : H.Sampled d M L a W S)
include t

omit t in
theorem ordinary_iff : q ∈ H.ordList L a ↔
    q ∈ H.sourceBook L a ∧ sourceFlag L a q.top=true := List.mem_filter

theorem sole (hq : q ∈ H.ordList L a) :
    localEdges M S q=[repEdge M S q] := by
  obtain ⟨ha,hb⟩ := ordinary_iff.mp hq
  obtain ⟨e,he⟩ := t.one ha hb
  simp [repEdge,localEdges,he]

theorem rep_owner (hq : q ∈ H.ordList L a) :
    q.owns (some (repEdge M S q).1) (some (repEdge M S q).2)=true :=
  (t.connector (ordinary_iff.mp hq).1).own _ (by rw [t.sole hq];simp)

theorem rep_mem (hq : q ∈ H.ordList L a) :
    repEdge M S q ∈ H.sampleTree d M L a S :=
  frame_has (F:=localEdges M S) (ordinary_iff.mp hq).1 (by rw [t.sole hq];simp) _ _

theorem rep_price (hq : q ∈ H.ordList L a) : H.face d (repEdge M S q)=q.p := by
  obtain ⟨ha,hb⟩ := ordinary_iff.mp hq
  obtain ⟨e,he⟩ := t.one ha hb
  have hm : e ∈ S q := by rw [he];simp
  have hu : repEdge M S q=graphEnd (ends M) e := by simp [repEdge,localEdges,he]
  rw [hu,t.face_eq ha hm]
  exact (t.prepared.plan.active_fee ha hb (List.mem_filter.mp (t.on_source ha hm)).2).1

theorem rep_inj (hq : q ∈ H.ordList L a) (hr : r ∈ H.ordList L a)
    (he : repEdge M S q=repEdge M S r) : q=r := by
  have hh := t.rep_owner hq
  rw [he] at hh
  exact t.joined.unique_owner (ordinary_iff.mp hq).1 (ordinary_iff.mp hr).1 hh (t.rep_owner hr)

theorem ord_distinct : (H.ordList L a).Nodup := t.joined.unique.filter _

theorem edges_distinct : (H.ordEdges M L a S).Nodup := by
  apply List.pairwise_map.mpr
  apply t.ord_distinct.imp_of_mem
  intro q r hq hr he hg
  exact he (t.rep_inj hq hr hg)

theorem ord_total : rs (H.ordEdges M L a S) (H.face d) = H.Wzero L a := by
  rw [ordEdges,rs_map]
  refine Eq.trans (rs_congr (g:=Branch.p) fun q hq => t.rep_price hq) ?_
  rw [ordList,rs_filter,Wzero]
  apply rs_congr
  intro r _
  cases ha : sourceFlag L a r.top <;> simp [sourceFace,ha]

#print axioms ord_total
end Sampled
end ConstrainedForest.Instance.TrailSystem
