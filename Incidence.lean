import GroupMax
/-! Reading a recorded trail in order. Incidences are undirected.
An exterior node or terminal is never an intermediate node. -/
set_option autoImplicit false
namespace ConstrainedForest.Off
variable {n m : Nat}
abbrev Relation (n m : Nat) := Node n → Fin m → Node n → Prop
inductive Sequence (J : Relation n m) (T : BSet (Node n)) :
    Node n → List (Fin m) → Node n → Prop
  | one {x y e} (step : J x e y) : Sequence J T x [e] y
  | more {x u y e es} (step : J x e u) (inner : T u = false)
      (tail : Sequence J T u es y) : Sequence J T x (e::es) y

namespace Sequence
variable {J : Relation n m} {T : BSet (Node n)}
    {x y z : Node n} {es fs : List (Fin m)}
theorem join (h : Sequence J T x es y) (k : Sequence J T y fs z) (hy : T y = false) :
    Sequence J T x (es ++ fs) z := by
  induction h with
  | one h => exact .more h hy k
  | more h hu _ ih => exact .more h hu (ih k hy)
theorem flip (hs : ∀ {a b e}, J a e b → J b e a) (h : Sequence J T x es y) :
    Sequence J T y es.reverse x := by
  induction h with
  | one h => exact .one (hs h)
  | more h hu _ ih =>
    rw [List.reverse_cons]
    exact ih.join (.one (hs h)) hu

theorem not_nil (h : Sequence J T x es y) : es ≠ [] := by
  cases h <;> simp
end Sequence
end ConstrainedForest.Off

namespace ConstrainedForest.Instance
open Off
variable (I : Instance)
def traverses (K : I.Cut) (y : I.Point) : Relation I.n I.m := fun a e b =>
  0 < y e ∧ ((I.portNode K (I.left e) = a ∧ I.portNode K (I.right e) = b) ∨
             (I.portNode K (I.right e) = a ∧ I.portNode K (I.left e) = b))
def stepTo (K : I.Cut) (a : Node I.n) (e : Fin I.m) :=
  if I.portNode K (I.left e) = a then I.portNode K (I.right e) else I.portNode K (I.left e)
variable {K P : I.Cut} {y : I.Point} {a b : Node I.n} {e : Fin I.m}
theorem traverses_rev (h : I.traverses K y a e b) : I.traverses K y b e a :=
  ⟨h.1,h.2.elim (fun h => .inr h.symm) (fun h => .inl h.symm)⟩
theorem stepTo_eq (h : I.traverses K y a e b) : I.stepTo K a e = b := by
  unfold stepTo
  rcases h.2 with h|h <;> split <;> grind

theorem record_chain {p : Wire I.n I.m} (hn : I.normal y)
    (ht : Record (I.copyGraph K y) (marked P) p) :
    Sequence (I.traverses K y) (marked P) p.src p.marks p.dst := by
  induction ht with
  | init hp =>
    obtain ⟨e,he,rfl⟩ := I.graph_mem hn hp
    exact .one ⟨he,.inl ⟨rfl,rfl⟩⟩
  | flip _ ih => exact ih.flip (fun h => I.traverses_rev h)
  | @splice p q _ _ mid out i j =>
    rw [← mid] at j
    exact i.join j out

theorem traverses_inner {x z : I.Vertex} (h : I.traverses K y (some x) e (some z)) :
    K x = true ∧ K z = true ∧ I.internalEdges K y e = true ∧
    I.paid K e = I.price e ∧ ((I.left e = x ∧ I.right e = z) ∨
      (I.right e = x ∧ I.left e = z)) := by
  rcases h with ⟨hp,⟨ha,hb⟩|⟨ha,hb⟩⟩ <;>
    obtain ⟨hl,rfl⟩ := I.port_some ha <;> obtain ⟨hr,rfl⟩ := I.port_some hb <;>
    simp [internalEdges,BSet.cap,inner,support,paid,hl,hr,hp]
end ConstrainedForest.Instance
