import Walk
/-! A copy with two inside ends becomes a physical leg.
Access edges stay in the original record and have zero interior length. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open Off Kruskal BSet

variable (I : Instance)
def singleLeg (a b : Node I.n) (l : Rat) : List (Leg I.Vertex) :=
  match a,b with
  | some x,some z => [⟨x,z,l⟩]
  | _,_ => []
def readMarks (K : I.Cut) (a : Node I.n) : List (Fin I.m) → List (Leg I.Vertex)
  | [] => []
  | e::es =>
    let b := I.stepTo K a e
    I.singleLeg a b (I.paid K e) ++ readMarks K b es

variable {K : I.Cut} {y : I.Point} {a b : Node I.n} {e : Fin I.m}
theorem read_step (he : I.traverses K y a e b) (es : List (Fin I.m)) :
    I.readMarks K a (e::es) = I.singleLeg a b (I.paid K e) ++ I.readMarks K b es := by
  rw [readMarks,I.stepTo_eq he]
theorem single_span (he : I.traverses K y a e b) :
    span (I.singleLeg a b (I.paid K e)) = I.paid K e := by
  by_cases hi : I.inner K e = true
  · obtain ⟨hl,hr⟩ := (Bool.and_eq_true _ _).mp hi
    rcases he.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [singleLeg,portNode,hl,hr]
  · cases a <;> cases b <;> simp [singleLeg,paid,hi]

namespace TrailSystem
variable {I : Instance} (H : I.TrailSystem)
def tape (p : Trail I) := I.readMarks H.K p.src p.marks
structure Ground (d : Table I.n) (i : Leg I.Vertex) : Prop where
  left : H.K i.x = true
  right : H.K i.y = true
  nn : 0 ≤ i.len
  bounded : d i.x i.y ≤ i.len

namespace Placed
variable {H} {d : Table I.n} {y : I.Point} {a b : Node I.n} {es : List (Fin I.m)}
    {p : Trail I} (h : H.Placed d y)
include h
theorem single_ground {e : Fin I.m} (he : I.traverses H.K y a e b) :
    ∀ i ∈ I.singleLeg a b (I.paid H.K e), H.Ground d i := by
  cases a <;> cases b <;> simp only [singleLeg,List.not_mem_nil,false_implies,implies_true,
    List.mem_singleton,forall_eq] 
  have q := h.passage he
  exact ⟨q.1,q.2.1,I.paid_nn _ _,q.2.2.2⟩

theorem read_ground (ht : Sequence (I.traverses H.K y) (marked H.P) a es b) :
    span (I.readMarks H.K a es) = rs es (I.paid H.K) ∧
    ∀ i ∈ I.readMarks H.K a es, H.Ground d i := by
  induction ht with
  | one he =>
    rw [I.read_step he,readMarks,List.append_nil,rs_cons,rs_nil,Rat.add_zero]
    exact ⟨I.single_span he,h.single_ground he⟩
  | more he _ _ ih =>
    rw [I.read_step he,span_append,I.single_span he,ih.1,rs_cons]
    exact ⟨rfl,fun i hi => (List.mem_append.mp hi).elim (h.single_ground he i) (ih.2 i)⟩

theorem length (hp : p ∈ H.G) : span (H.tape p) = H.pathCost p :=
  (h.read_ground (h.trace p hp)).1
theorem ground (hp : p ∈ H.G) : ∀ i ∈ H.tape p, H.Ground d i :=
  (h.read_ground (h.trace p hp)).2

theorem chain_walk (ht : Sequence (I.traverses H.K y) (marked H.P) a es b)
    {x z : I.Vertex} (ha : a = some x) (hb : b = some z) :
    Walk (H.Ground d) x (I.readMarks H.K a es) z := by
  induction ht generalizing x z with
  | one he =>
    subst_vars
    rw [I.read_step he,readMarks,List.append_nil]
    exact Walk.one (h.single_ground he _ List.mem_cons_self)
  | @more a u b e es he hu _ ih =>
    subst_vars
    cases u with
    | none => contradiction
    | some w =>
      rw [I.read_step he]
      exact Walk.cons (h.single_ground he _ List.mem_cons_self) (ih rfl rfl)

theorem walk {k : Key I} (hp : p ∈ H.G) (hk : label (I:=I) p = some k) :
    Walk (H.Ground d) k.1 (H.tape p) k.2 :=
  h.chain_walk (h.trace p hp) (label_iff.mp hk).1 (label_iff.mp hk).2
end Placed
end TrailSystem
end ConstrainedForest.Instance
