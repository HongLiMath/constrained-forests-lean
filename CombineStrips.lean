import Bottleneck
/-! A genuine trial combines independently selected solutions on disjoint
strips and passes along every tested original row. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

theorem Blocks.zero_by_pieces {n : Nat} (B : Blocks (Fin n)) {f : BSet (Fin n) → Bool}
    (pf : Proper f) (X : BSet (Fin n)) (h : ∀ v, f (cap (B.fiber v) X) = false) :
    f X = false := by
  let D := Blocks.byLabel (fun u => (B.rep u,X u))
  have he : D.stable X := by
    intro u v hu
    simp [D,Blocks.byLabel] at hu
    exact hu.2
  apply D.zero_of_classes pf (List.finRange n) X he (fun v _ => mem_all v)
  intro u hu
  have ht : D.cell u = cap (B.fiber (B.rep u)) X := by
    apply BSet.ext
    intro v
    simp only [D,Blocks.byLabel,decide_eq_true_eq,Prod.mk.injEq,cap,Bool.and_eq_true,B.fiber_mem,hu]
    grind
  rw [ht,h]

namespace Instance
variable (I : Instance)
def unionEdges {α : Type} (xs : List α) (F : α → I.Edges) : I.Edges :=
  fun e => xs.any (fun v => F v e)
theorem union_mem {α : Type} {xs : List α} {F : α → I.Edges} {e : Fin I.m} :
    I.unionEdges xs F e = true ↔ ∃ v ∈ xs, F v e = true := List.any_eq_true
theorem union_contains {α : Type} {xs : List α} {F : α → I.Edges} {a : α}
    (ha : a ∈ xs) : sub (F a) (I.unionEdges xs F) :=
  fun _ he => I.union_mem.mpr ⟨_,ha,he⟩
theorem union_cost {α : Type} (xs : List α) (F : α → I.Edges) :
    I.cost (I.unionEdges xs F) ≤ rs xs (fun a => I.cost (F a)) := by
  induction xs with
  | nil =>
    have he : I.unionEdges [] F = nil := rfl
    rw [he,← I.price_actual,I.zero_price,rs_nil]
    exact Rat.le_refl
  | cons a xs ih =>
    have he : I.unionEdges (a::xs) F = cup (F a) (I.unionEdges xs F) := rfl
    rw [he,rs_cons]
    exact Rat.le_trans (I.cost_union _ _) (Rat.add_le_add_left.mpr ih)

namespace Site
variable {I : Instance} (w : I.Site)
def satisfies (v : I.Vertex) (F : I.Edges) : Prop :=
  ∀ X, I.misses F X → I.f (cap (w.strip v) X) = false

def admissible (v : I.Vertex) (F : I.Edges) : Bool :=
  if hz : I.f (w.strip v) = false then
    (I.restricted (w.strip v) hz).test F && (List.finRange I.m).all (fun e => !F e || w.available v e)
  else false

def localBest (v : I.Vertex) (xs : List I.Edges) :=
  I.pick I.price (w.admissible v) (w.plain v::xs)
def selected (b : I.Vertex → I.Batch) (v : I.Vertex) := w.localBest v (b v).trials
def Fcost (b : I.Vertex → I.Batch) (v : I.Vertex) := I.cost (w.selected b v)
def assemble (b : I.Vertex → I.Batch) := I.unionEdges (List.finRange I.n) (w.selected b)
def combine (b : I.Vertex → I.Batch) : I.Batch where
  trials := [w.assemble b]
  rows := (List.finRange I.n).flatMap (fun v => (b v).rows)

theorem passes_strip {b : I.Vertex → I.Batch} (ha : (w.combine b).Passes w.y)
    (v : I.Vertex) : (b v).Passes w.y := by
  intro r hr
  exact ha r (List.mem_flatMap.mpr ⟨v,mem_all v,hr⟩)

namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem validate {v : I.Vertex} {F : I.Edges} :
    w.admissible v F = true ↔ w.satisfies v F ∧ sub F (w.available v) := by
  rw [admissible,dif_pos (h.strip_zero v),Bool.and_eq_true,test_spec,I.restricted_feasible,
    List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro hs e he
    have := hs e (mem_all e)
    simp [he] at this
    exact this
  · intro hs e _
    cases he : F e with
    | true => simp [hs e he]
    | false => simp

theorem local_best_le {v : I.Vertex} {xs : List I.Edges} {F : I.Edges}
    (hm : F ∈ w.plain v::xs) (hf : w.satisfies v F) (hs : sub F (w.available v)) :
    I.cost (w.localBest v xs) ≤ I.cost F := by
  have hb := (I.pick_spec (c:=I.price) hm (h.validate.mpr ⟨hf,hs⟩)).2.2
  rw [I.price_actual,I.price_actual] at hb
  exact hb

theorem selection_spec (b : I.Vertex → I.Batch) (v : I.Vertex) :
    w.satisfies v (w.selected b v) ∧ sub (w.selected b v) (w.available v) ∧
      w.Fcost b v ≤ 2*w.Ypart v := by
  obtain ⟨hs,hf,hc⟩ := h.plain_spec v
  have hv : w.admissible v (w.plain v) = true := h.validate.mpr ⟨hf,hs⟩
  have hm : w.plain v ∈ w.plain v::(b v).trials := List.mem_cons_self
  have hh := h.validate.mp (I.pick_spec (c:=I.price) hm hv).2.1
  exact ⟨hh.1,hh.2,Rat.le_trans (h.local_best_le hm hf hs) hc⟩

theorem assembled_sub (b : I.Vertex → I.Batch) : sub (w.assemble b) w.M := by
  intro e he
  obtain ⟨v,_,hv⟩ := I.union_mem.mp he
  exact w.available_sub v _ ((h.selection_spec b v).2.1 e hv)
end Good

namespace Narrow
variable {w : I.Site} (h : w.Narrow)
include h
theorem assembled (b : I.Vertex → I.Batch) : w.G.feasible (w.assemble b) := by
  rw [feasible_cuts]
  intro X hx
  apply w.zones.zero_by_pieces w.G.proper
  intro v
  have hsel := (h.toGood.selection_spec b v).1
  have hs : I.misses (w.selected b v) X := by
    intro e he
    exact hx e (I.union_contains (F:=w.selected b) (mem_all v) e he)
  have hv : w.G.f (cap (w.strip v) X) = false := by
    change I.f (cap w.U (cap (w.strip v) X)) = false
    rw [cap_eq_of_sub (sub_trans (cap_left _ _) (w.strip_sub v))]
    exact hsel _ hs
  rw [← hv]
  apply w.G.proper.trace_congr
  intro u hu
  rw [w.terminal_restricted] at hu
  simp [strip,cap,h.retained _ hu]

theorem combine_cost (b : I.Vertex → I.Batch) :
    w.C (w.combine b).trials ≤ rs (List.finRange I.n) (w.Fcost b) := by
  have hm : w.assemble b ∈ w.defaultF::(w.combine b).trials := by simp [combine]
  exact Rat.le_trans (w.winner_le _ hm (h.assembled b) (h.toGood.assembled_sub b))
    (I.union_cost _ _)
end Narrow
end Site
end Instance
end ConstrainedForest
