import PTMultiplier
import PTRecurse
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A complete update has additive binary growth. Row coefficients are already bounded in the original data type. The right-hand side is not needed in the update. -/
open Instance
namespace BudgetProjection
variable {I : Instance} {v : I.Point} {b g : Rat} {k : Nat}

theorem small (r : I.Row) (e : Fin I.m) : OnGrid 1 2 (r.coeff e:Rat) := by
  refine ⟨(r.coeff e:Int),?_,?_⟩
  · rw [Int.natAbs_natCast]
    exact r.small e
  rw [show ((1:Nat):Rat)=1 by rfl,Rat.mul_one,Rat.intCast_natCast]

theorem moved (r : I.Row) (t : Rat) (h : VectorGrid I k v) :
    VectorGrid I (k+rsize t+3) (r.move v t) := by
  obtain ⟨d,hd,hv⟩ := h
  have ht := Scale.den t
  refine ⟨d*t.den,(hd.mul ht).mono (Nat.le_add_right ..),?_⟩
  intro e
  have ha := ((OnGrid.self t).mul (small r e)).extend hd
  rw [Nat.mul_one,← Nat.add_assoc] at ha
  exact (((hv e).enlarge ht).mono (Nat.le_add_right _ 2)).add ha

def increase (I : Instance) (g b : Rat) := rsize (Row.stepLen I g)+3+
  projectHeight I (Contraction.bits I) (rsize b)

theorem update (r : I.Row) (h : VectorGrid I k v) :
    VectorGrid I (k+increase I g b) (r.update b g v) := by
  unfold increase
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact project b (moved r _ h) (Contraction.price I)

theorem limited {X : Scope} {J : X.dom → Instance} {f a : X.dom → Rat}
    (hi : Ok (kInst X) J) (hf : WQ X f) (ha : WQ X a) :
    Limited X (fun i => increase (J i) (f i) (a i)) := by
  have hs := Rules.ConstrainedForest.Instance.Row.stepLen X J hi f hf
  have hm := Limited.of_read (n:=fun i => (J i).m) hi.2.1
  have hp : Limited X (fun i => Contraction.bits (J i)) :=
    Limited.size ((Codec.rat X).fn hi.2.1) (a:=fun i => (J i).price) hi.2.2.2.2.1
  have hq := (hp.add hp).add hm
  have hr := (hq.add hq).add (.const X 4)
  have he := (((hp.add hm).add (Limited.size (Codec.rat X) ha)).add (.const X 1)).add hr
  exact ((Limited.size (Codec.rat X) hs).add (.const X 3)).add ((he.add hp).add (.const X 1))

theorem zero (I : Instance) : VectorGrid I 0 (fun _ => 0) :=
  ⟨1,Scale.one,fun _ => .zero ..⟩

variable (s : I.Forest) (A : I.Rounder) (g b : Rat)
def advance (v : I.Point) :=
  match I.nextPoint g s A b v with
  | .inl _ => v
  | .inr w => w
def emit (v : I.Point) : List I.Forest :=
  match I.nextPoint g s A b v with
  | .inl F => [F]
  | .inr _ => []
def start (I : Instance) : I.Point := fun _ => 0
def first {α : Type} (xs : List α) := xs.head?

pt_derive advance
pt_derive emit
pt_derive start
pt_derive first

theorem sizes (j : Nat) :
    VectorGrid I (increase I g b*j) (Trace.state (advance s A g b) (start I) j) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Trace.state]
    exact zero I
  | succ j ih =>
    let u := Trace.state (advance s A g b) (start I) j
    rw [Nat.mul_succ,Trace.state]
    change VectorGrid I _ (advance s A g b u)
    unfold advance nextPoint
    cases A (I.clipped g u) with
    | inl _ => exact ih.mono (Nat.le_add_right ..)
    | inr r => exact update r ih

theorem trace (k : Nat) (v : I.Point) :
    first (Trace.output (advance s A g b) (emit s A g b) v k) =
      ((I.routine g s A).run b k v).1 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Trace.succ,Routine.run]
    dsimp only [Instance.routine]
    cases he : I.nextPoint g s A b v with
    | inl F =>
      rw [show emit s A g b v = [F] by simp [emit,he]]
      rfl
    | inr t =>
      rw [show emit s A g b v = [] by simp [emit,he],
        show advance s A g b v = t by simp [advance,he],List.nil_append]
      exact ih t
end BudgetProjection
end ConstrainedForest.PT
