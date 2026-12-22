import FractionalProgram
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.Instance
open BSet
/-! Recovering a partition certificate from the coefficients of an
extended triple row. A point that passes cut separation and violates
this row must have two disjoint, individually required components of
the zero-coefficient graph whose union is also required. -/
set_option maxHeartbeats 650000
variable {I : Instance}

def partitionRow (I : Instance) (A B : I.Cut) : I.Row :=
  ⟨fun e => bit (I.cutBit A e || I.cutBit B e),2,
    fun _ => Nat.le_trans (bit_le _) (by decide),by decide⟩

inductive OriginalRow (I : Instance) : I.Row → Prop where
  | cut (S : I.Cut) (h : I.f S=true) : OriginalRow I (I.cutRow S)
  | partition (A B : I.Cut) (hd : disj A B) (ha : I.f A=true) (hb : I.f B=true)
      (hc : I.f (compl (cup A B))=true) : OriginalRow I (I.partitionRow A B)
  | incompat {l : Nat} (P : I.Packing l) (hl : 0 < l) : OriginalRow I (P.incompat hl)

theorem partitionRow_dot (A B : I.Cut) (x : I.Point) :
    (I.partitionRow A B).dot x = I.partitionWeight x A B := by
  simp only [Row.dot,partitionRow,partitionWeight,bit_cast]

theorem Relaxation.original {x : I.Point} (hx : I.Relaxation x)
    {r : I.Row} (hr : I.OriginalRow r) : (r.rhs:Rat) ≤ r.dot x := by
  cases hr with
  | cut S h => exact hx.cut S h
  | partition A B hd ha hb hc =>
    rw [partitionRow_dot]
    exact hx.triple A B hd ha hb hc
  | incompat P hl => exact hx.incompat P hl

namespace Row
variable (r : I.Row)
def zeros : I.Edges := fun e => decide (r.coeff e=0)
def block (v : I.Vertex) := (I.components r.zeros).cell v
def face (p : I.Vertex × I.Vertex) : I.Row := I.partitionRow (r.block p.1) (r.block p.2)
def accepts (x : I.Point) (p : I.Vertex × I.Vertex) :=
  let A := r.block p.1
  let B := r.block p.2
  !A p.2 && I.f A && I.f B && I.f (compl (cup A B)) &&
    decide ((r.face p).dot x < 2)
def pair (x : I.Point) := (Kruskal.allPairs I.n).find? (r.accepts x)
def normalize (x : I.Point) : I.Row :=
  match r.pair x with
  | some p => r.face p
  | none => r

theorem accepted {x : I.Point} {p : I.Vertex × I.Vertex} (hp : r.pair x=some p) :
    I.OriginalRow (r.face p) ∧ (r.face p).violated x := by
  have hs := List.find?_some hp
  simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨hd,ha⟩,hb⟩,hc⟩,h⟩ := hs
  exact ⟨.partition _ _ ((I.components r.zeros).distinct hd) ha hb hc,h⟩
end Row

namespace Packing
variable (P : I.Packing 3) {x : I.Point}
theorem stablePart (i : Fin 3) :
    (I.components P.triple.zeros).stable (P.part i) := by
  apply (I.components_spec _ _).mpr
  intro e he
  apply Classical.byContradiction
  intro hn
  have hh := (P.touched e).mpr ⟨i,(I.cutBit_iff _ _).mpr hn⟩
  simp [Row.zeros,triple,hh,bit] at he

theorem refineTriple :
    ∃ (v : Fin 3 → I.Vertex) (Q : I.Packing 3),
      Q.part = fun i => P.triple.block (v i) := by
  let D := I.components P.triple.zeros
  have hs := fun i => D.nonzero_class I.proper (P.stablePart i) (P.required i)
  let v := fun i => Classical.choose (hs i)
  have hv : ∀ i, P.part i (v i)=true ∧ I.f (D.cell (v i))=true :=
    fun i => Classical.choose_spec (hs i)
  have hm : ∀ i, sub (D.cell (v i)) (P.part i) :=
    fun i => D.sub_of_stable (P.stablePart i) (hv i).1
  exact ⟨v,⟨fun i => D.cell (v i),fun i => (hv i).2,
    fun i j a hi hj => P.unique _ _ _ (hm i a hi) (hm j a hj)⟩,rfl⟩

theorem refineBound (hx : I.inBox x) (Q : I.Packing 3) (v : Fin 3 → I.Vertex)
    (he : Q.part = fun i => P.triple.block (v i)) :
    Q.triple.dot x ≤ P.triple.dot x := by
  simp only [Row.dot,triple,bit_cast]
  apply rs_mono_fin
  intro e
  apply Rat.mul_le_mul_of_nonneg_left _ (hx e).1
  apply ind_mono
  intro h
  obtain ⟨i,hi⟩ := (Q.touched e).mp h
  cases hp : P.hits e with
  | true => rfl
  | false =>
    have hz : P.triple.zeros e=true := by simp [Row.zeros,triple,hp,bit]
    have hs := (I.components P.triple.zeros).stable_cell (v i)
    rw [he] at hi
    exact False.elim (((I.cutBit_iff _ _).mp hi) (hs _ _ (I.edge_connected hz)))
end Packing
end ConstrainedForest.Instance
