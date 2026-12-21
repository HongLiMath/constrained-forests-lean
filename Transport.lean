import CopyGraph
/-! Translation from an arbitrary cut of the split graph back to a
physical cut. No choice of side for the exterior is prescribed. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
namespace Off
variable {n m : Nat}
def fromOutside (X : BSet (Node n)) : BSet (Fin n) := fun u => X (some u) != X none
def up (X : BSet (Fin n)) : BSet (Node n)
  | none => false
  | some u => X u
def marked (P : BSet (Fin n)) : BSet (Node n)
  | none => true
  | some u => P u

theorem outside_up (X : BSet (Fin n)) : fromOutside (up X) = X := by
  funext u
  simp [fromOutside,up]

theorem negate_both (a b c : Bool) : ((a != c) != (b != c)) = (a != b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem outside_ne {X : BSet (Node n)} {a b : Fin n} (h : X (some a) ≠ X (some b)) :
    fromOutside X a ≠ fromOutside X b := by
  unfold fromOutside
  cases ha : X (some a) <;> cases hb : X (some b) <;> cases X none <;> grind

theorem size_pos (H : Net n m) (X : BSet (Node n)) : 0 ≤ size H X :=
  rs_nonneg (fun _ _ => ind_nonneg _)
end Off
open Off
namespace Instance
variable (I : Instance)
theorem node_side (K : I.Cut) (X : BSet (Node I.n)) (u : I.Vertex) :
    cap K (fromOutside X) u = (X (I.portNode K u) != X none) := by
  cases he : K u <;> simp [cap,portNode,he,fromOutside]

theorem atom_hit (K : I.Cut) (X : BSet (Node I.n)) (e : Fin I.m) :
    Wire.hit X (I.atom K e) = ind (I.cutBit (cap K (fromOutside X)) e) := by
  rw [cutBit,I.node_side,I.node_side,negate_both]
  rfl

theorem graph_cap {w : I.Site} (h : w.Good) (K : I.Cut) (X : BSet (Node I.n)) :
    I.copySize * Off.size (I.copyGraph K w.y) X =
      I.capY w.scaled (cap K (fromOutside X)) := by
  unfold Off.size
  rw [I.graph_sum,← rs_smul,I.capY_sum]
  apply rs_congr
  intro e _
  rw [← Rat.mul_assoc,I.copy_exact h,I.atom_hit]

theorem graph_out {w : I.Site} (h : w.Good) (K : I.Cut) :
    I.copySize * Off.size (I.copyGraph K w.y) (up all) = I.capY w.scaled K := by
  rw [I.graph_cap h,outside_up,show cap K all = K by funext u; simp [cap,all]]

structure TrailSystem where
  P : I.Cut
  K : I.Cut
  G : Net I.n I.m

namespace TrailSystem
variable {I : Instance} (H : I.TrailSystem)
def degree (X : I.Cut) := I.copySize * Off.size H.G (up X)
def r₀ := H.degree all
def massCost := I.copySize * rs H.G (Wire.value (I.paid H.K))
def Separates (X : I.Cut) : Prop :=
  (∃ a, H.P a = true ∧ X a = true) ∧ (∃ b, H.P b = true ∧ X b = false)

theorem degree_nonneg (X : I.Cut) : 0 ≤ H.degree X :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (Off.size_pos _ _)

theorem transports {y : I.Point} (hr : Reduction (I.copyGraph H.K y) H.G (marked H.P))
    {a b : Node I.n} (ha : marked H.P a = true) (hb : marked H.P b = true)
    {X : I.Cut} (hx : up X a ≠ up X b) {w : I.Site} (hw : w.Good) (hy : y = w.y) :
    ∃ Y : BSet (Node I.n), Y a ≠ Y b ∧ I.capY w.scaled (cap H.K (fromOutside Y)) ≤ H.degree X := by
  subst y
  obtain ⟨Y,hs,hc⟩ := hr.keep _ _ ha hb _ hx
  refine ⟨Y,hs,?_⟩
  rw [← I.graph_cap hw]
  exact Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt I.copy_pos)
end TrailSystem
end Instance
end ConstrainedForest
