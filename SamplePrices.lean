import EdgePrices
/-! Relate the tree on vertices to the link tickets and the excess for the fixed outcome. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def sampleBill := rs (H.sourceBook L a) (fun q => rs (S q) (Link.ticket H d))
def treeExtra := rs (H.sourceBook L a) (fun q => rs (S q) (H.sourcePrice d L a q))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

namespace Sampled
variable (t : H.Sampled d M L a W S)
include t

theorem joined : Joined (H.coarseBott d) H.P (H.sourceBook L a) (localEdges M S) :=
  t.prepared.plan.regional_layout.change fun _ hq hr =>
    ⟨t.prepared.plan.pass.after.survivor hr,t.connector hq⟩

theorem on_source (hq : q ∈ H.sourceBook L a) (he : e ∈ S q) :
    e ∈ H.localList d M q := (t.chosen q hq).2.1 _ he

theorem face_eq (hq : q ∈ H.sourceBook L a) (he : e ∈ S q) :
    H.face d (graphEnd (ends M) e) = e.price H d := by
  obtain ⟨h1,h2,_⟩ := end_info M (t.prepared.plan.legal hq).2.1
    (List.mem_filter.mp (t.on_source hq he)).2
  rw [Link.price,h1,h2]
  rfl

theorem face_pos (hq : q ∈ H.sourceBook L a) (he : e ∈ S q) :
    0 < H.face d (graphEnd (ends M) e) := by
  rw [t.face_eq hq he]
  exact (t.prepared.plan.regional_fee hq (List.mem_filter.mp (t.on_source hq he)).2).1

theorem tree_local (hf : H.TrailBound d) (hq : q ∈ H.sourceBook L a) (he : e ∈ S q) :
    H.treeFee d (graphEnd (ends M) e) ≤ e.ticket H d := by
  obtain ⟨hs,hl,_⟩ := t.prepared.plan.legal hq
  have hh := (from_inventory hf hs hl (t.on_source hq he)).price
  rw [treeFee,if_neg (Rat.ne_of_gt (t.face_pos hq he)),t.face_eq hq he]
  split
  · exact e.ticket_ge H d
  · exact Rat.le_trans hh (e.length_bound H d)

theorem ticket_identity :
    H.sampleBill d L a S=H.Wzero L a+H.treeExtra d L a S := by
  rw [sampleBill,treeExtra,Wzero,←rs_add]
  apply rs_congr
  intro q hq
  rw [rs_congr (xs:=S q) (f:=Link.ticket H d) (g:=fun e =>
    sourceFace (sourceFlag L a) q + H.sourcePrice d L a q e)
    (fun _ he => t.prepared.ticket_split hq (t.on_source hq he)),rs_add]
  cases ha : sourceFlag L a q.top with
  | false => simp [sourceFace,ha]
  | true =>
    obtain ⟨e,he⟩ := t.one hq ha
    simp [he]

theorem tree_bound (hf : H.TrailBound d) :
    rs (H.sampleTree d M L a S) (H.treeFee d) ≤ H.sampleBill d L a S := by
  have hz (B : I.Cut) : rs (atTip (H.coarseBott d) B) (H.treeFee d) = 0 := by
    apply rs_eq_zero
    intro i hi
    rw [treeFee,if_pos (show H.face d i=0 from (on_tip hi).2.2)]
  simp only [sampleTree,frame,strand,rs_append,rs_flat,hz,rs_zero,Rat.zero_add,
    Rat.add_zero,localEdges,rs_map,sampleBill]
  exact rs_mono fun _ hq => rs_mono fun _ he => t.tree_local hf hq he

#print axioms ticket_identity
#print axioms tree_bound
end Sampled
end ConstrainedForest.Instance.TrailSystem
