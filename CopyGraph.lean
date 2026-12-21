import CompleteSplit
/-! The even multigraph at the retained core. Outside endpoints become
none. Inert loops at none do not contribute to cost or capacity. -/
set_option autoImplicit false
namespace ConstrainedForest
open Off BSet
variable {α β : Type}
theorem rs_copies (a : α) (k : Nat) (f : α → Rat) :
    rs (List.replicate k a) f = (k:Rat)*f a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,rs_cons,ih,Rat.natCast_add,Rat.natCast_ofNat]
    grind

theorem rs_flat (xs : List α) (g : α → List β) (f : β → Rat) :
    rs (xs.flatMap g) f = rs xs (fun a => rs (g a) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,rs_append,ih,rs_cons]

theorem double_euler {n m : Nat} (G : Net n m) : Euler (G ++ G) := by
  intro X
  let j := fun p : Wire n m => X p.src != X p.dst
  refine ⟨((G.filter j).length:Int),?_⟩
  unfold Off.size
  rw [rs_append,Rat.intCast_natCast,← rs_ind]
  change rs G (Wire.hit X) + rs G (Wire.hit X) = 2*rs G (Wire.hit X)
  grind

namespace Instance
variable (I : Instance)
def portNode (K : I.Cut) (a : I.Vertex) : Node I.n := if K a then some a else none
def atom (K : I.Cut) (e : Fin I.m) : Wire I.n I.m :=
  ⟨I.portNode K (I.left e),I.portNode K (I.right e),[e]⟩
def halfGraph (K : I.Cut) (y : I.Point) : Net I.n I.m :=
  (List.finRange I.m).flatMap (fun e => List.replicate (I.pairsAt y e) (I.atom K e))
def copyGraph (K : I.Cut) (y : I.Point) := I.halfGraph K y ++ I.halfGraph K y

theorem graph_euler (K : I.Cut) (y : I.Point) : Euler (I.copyGraph K y) :=
  double_euler _

theorem graph_sum (K : I.Cut) (y : I.Point) (f : Wire I.n I.m → Rat) :
    rs (I.copyGraph K y) f = rs (List.finRange I.m) (fun e => (I.copies y e:Rat)*f (I.atom K e)) := by
  unfold copyGraph halfGraph
  rw [rs_append,rs_flat,← rs_add]
  apply rs_congr
  intro e _
  unfold copies
  rw [rs_copies,Rat.natCast_mul,Rat.natCast_ofNat]
  grind

theorem graph_length {y : I.Point} (hn : I.normal y) (K : I.Cut) :
    (I.copyGraph K y).length ≤ I.m*(2*I.N^5) := by
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul,← Rat.mul_one ((I.copyGraph K y).length:Rat),
    ← rs_const,I.graph_sum]
  have h := rs_const (List.finRange I.m) ((2*I.N^5:Nat):Rat)
  rw [List.length_finRange] at h
  rw [← h]
  apply rs_mono
  intro e _
  rw [Rat.mul_one]
  exact Rat.natCast_le_natCast.mpr (I.copies_bound hn e)

theorem graph_mem {K : I.Cut} {y : I.Point} (hn : I.normal y) {p : Wire I.n I.m}
    (hp : p ∈ I.copyGraph K y) : ∃ e, 0 < y e ∧ p = I.atom K e := by
  have hh : p ∈ I.halfGraph K y := (List.mem_append.mp hp).elim id id
  obtain ⟨e,_,he⟩ := List.mem_flatMap.mp hh
  obtain ⟨h1,h2⟩ := List.mem_replicate.mp he
  exact ⟨e,(I.copies_live hn e).mp (by unfold copies; omega),h2⟩

def paid (K : I.Cut) : I.Point := fun e => if I.inner K e then I.price e else 0

theorem graph_cost {w : I.Site} (h : w.Good) (K : I.Cut) :
    I.copySize * rs (I.copyGraph K w.y) (Wire.value (I.paid K)) =
      I.internalCost K w.scaled := by
  rw [I.graph_sum,← rs_smul]
  apply rs_congr
  intro e _
  rw [← Rat.mul_assoc,I.copy_exact h]
  simp only [Wire.value,atom,rs_cons,rs_nil,Rat.add_zero,paid]
  split <;> grind

end Instance
end ConstrainedForest
