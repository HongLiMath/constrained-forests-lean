import PTFrame
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! An exact simulation of the dependent recursive function. On a separating row all pending edge maps are discarded. On the other branch they are applied innermost first. -/
open Instance BSet
namespace Contraction
set_option maxHeartbeats 1500000
variable {I : Instance} (r : Rule) (y : I.Point) (q : Frame I)

def next := (dispatch q (r q.graph y)).1
def emit := (dispatch q (r q.graph y)).2

def Frame.bring : q.graph.Outcome → I.Outcome
  | .inl F => .inl F
  | .inr row => .inr (I.liftRow q.vertex q.cost q.valid row)

def applyMap (f : I.Edges → I.Edges) : I.Outcome → I.Outcome
  | .inl F => .inl (f F)
  | .inr row => .inr row

theorem finish_cons (f : I.Edges → I.Edges) (s : List (Token I)) :
    finish (.inr f :: s) = applyMap (I:=I) f (finish s) := by
  simp only [finish,List.flatMap_cons,rows,List.nil_append,List.foldr_cons,unwind]
  cases (s.flatMap rows).head? <;> rfl

theorem apply_expand (p : q.graph.Plan) (o : p.child.Outcome) :
    applyMap (I:=I) (q.unwind p) ((q.push p).bring o) = q.bring (p.expand o) := by
  cases o <;> rfl

theorem forward (k : Nat) :
    finish (Trace.output (next r y) (emit r y) q k) = q.bring (recurse r k q.graph y) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [recurse]
    split
    next h =>
      have ht := Trace.stop (next:=next r y) (send:=emit r y) (s:=q)
        (by simp [next,dispatch,h]) (by simp [emit,dispatch,h]) (k+1)
      rw [ht.1]
      rfl
    next h =>
      rw [Trace.succ]
      cases ha : r q.graph y with
      | separate row =>
        have ht : emit r y q = [.inl (I.liftRow q.vertex q.cost q.valid row)] := by
          simp [emit,dispatch,h,ha]
        rw [ht]
        rfl
      | merge p =>
        have ht : emit r y q = [.inr (q.unwind p)] := by simp [emit,dispatch,h,ha]
        have hn : next r y q = q.push p := by simp [next,dispatch,h,ha]
        rw [ht,hn,List.singleton_append,finish_cons,ih]
        exact apply_expand _ _ _

theorem same (k : Nat) :
    finish (Trace.output (next r y) (emit r y) (start I) k) = recurse r k I y := by
  rw [forward]
  have h (o : I.Outcome) : (start I).bring o = o := by cases o <;> rfl
  exact h _

theorem sizes (R : Subroutines) {b : Nat} (h : PricesAt q.graph b) (j : Nat) :
    PricesAt (Trace.state (next (decision R) y) q j).graph (b+increment I*j) := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Trace.state]
  | succ j ih =>
    let v := Trace.state (next (decision R) y) q j
    rw [Nat.mul_succ,← Nat.add_assoc,Trace.state]
    have hs : PricesAt v.graph (b+increment I*j+increment I) := by
      obtain ⟨d,hd,hp⟩ := ih
      exact ⟨d,hd.mono (Nat.le_add_right ..),fun e => (hp e).mono (Nat.le_add_right ..)⟩
    change PricesAt (next (decision R) y v).graph _
    unfold next dispatch
    split
    · exact hs
    cases ha : decision R v.graph y with
    | separate row => exact hs
    | merge p => exact decision_merge R _ ha ih
end Contraction
end ConstrainedForest.PT
