import PTBudget
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A shared bounded transducer for greedy gap selection and right bracketing. Each transition advances at most m+10. -/
namespace Gates
variable {α : Type} (p : Nat → Bool) (m : Nat) (stop : Nat → Bool)
    (send : Nat → Option Nat → List α)

def advance (i : Nat) := if stop i then none else seekGate p (i+m)
def next (u : Option Nat) := u.elim none (advance p m stop)
def emit (u : Option Nat) := u.elim [] (fun i => send i (advance p m stop i))
def stream (k i : Nat) := Trace.output (next p m stop) (emit p m stop send) (some i) k
pt_derive advance
pt_derive next
pt_derive emit

theorem next_bound (i k : Nat) :
    ∀ x, Trace.state (next p m stop) (some i) k = some x → x ≤ i+k*(m+10) := by
  induction k with
  | zero => simp [Trace.state]
  | succ k ih =>
    rw [Trace.state,Nat.succ_mul]
    intro x hx
    cases e : Trace.state (next p m stop) (some i) k with
    | none => rw [e] at hx; contradiction
    | some a =>
      have ha := ih a e
      rw [e] at hx
      change advance p m stop a = some x at hx
      unfold advance at hx
      split at hx
      · contradiction
      have := (seek_yes hx).2.1
      omega

theorem stream_cons (k i : Nat) :
    stream p m stop send (k+1) i =
      send i (advance p m stop i) ++
        (advance p m stop i).elim [] (stream p m stop send k) := by
  rw [stream,Trace.succ]
  change send i (advance p m stop i) ++ Trace.output (next p m stop)
    (emit p m stop send) (advance p m stop i) k = _
  cases advance p m stop i with
  | some t => rfl
  | none => rw [(Trace.stop (next:=next p m stop) (send:=emit p m stop send)
      (s:=none) rfl rfl k).1]; rfl

theorem cost (X : Scope) (A : X.dom → Type) (K : Kind X A)
    (p : X.dom → Nat → Bool) (hp : Ok ((kNat X).arr (kBool X)) p)
    (m : X.dom → Nat) (hm : WI X m)
    (b : X.dom → Nat → Bool) (hb : Ok ((kNat X).arr (kBool X)) b)
    (v : ∀ i, Nat → Option Nat → List (A i)) (hv : Ok ((kNat X).arr ((kNat X).opt.arr K.seq)) v)
    (k : X.dom → Nat) (hk : WI X k) (j : X.dom → Nat) (hj : WI X j) :
    Ok K.seq (fun i => stream (p i) (m i) (b i) (v i) (k i) (j i)) := by
  let U := (kNat X).opt
  have hs := (FitsOn.nat ((Limited.of_read hj).add
    ((Limited.of_read hk).mul ((Limited.of_read hm).add (.const X 10))))).opt
  have he : Ok (U.arr U) (fun i => next (p i) (m i) (b i)) := by
    intro Y f a ha
    exact Rules.ConstrainedForest.PT.Gates.next Y (fun i => p (f i)) (hp.weaken f)
      _ (hm.pull f) (fun i => b (f i)) (hb.weaken f) a ha
  have ho : Ok (U.arr K.seq) (fun i => emit (p i) (m i) (b i) (v i)) := by
    intro Y f a ha
    exact Rules.ConstrainedForest.PT.Gates.emit Y _ (K.pre f) (fun i => p (f i)) (hp.weaken f)
      _ (hm.pull f) (fun i => b (f i)) (hb.weaken f) (fun i => v (f i)) (hv.weaken f) a ha
  exact (Trace.cost (next:=fun i => next (p i) (m i) (b i))
    (send:=fun i => emit (p i) (m i) (b i) (v i)) hs
    (Ok.some (K:=kNat X) hj) hk @he @ho (fun i r hr x hx =>
      Nat.le_trans (next_bound _ _ _ _ _ _ hx) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _))).1
end Gates
abbrev Rules.ConstrainedForest.PT.Gates.stream := Gates.cost

open Gates Strata BSet Planar
theorem span_stream (p : Nat → Bool) (m k i : Nat) :
    stream p m (fun _ => false) (fun a t => t.elim [] fun u => [(a,u)]) k i =
      greedSpans p m k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [stream_cons,greedSpans]
    simp only [advance,Bool.false_eq_true,↓reduceIte]
    cases seekGate p (i+m) with
    | none => rfl
    | some u => simp [ih]

pt_via greedSpans using span_stream

variable {n : Nat}
def bracketPiece (p : Rat) (F : Nat → List (Mask n)) (j i : Nat) (u : Option Nat) :=
  if j ≤ i+10 then fan p (cutSpan F i j) else
    u.elim [] fun t => forkAt p (unite (cutSpan F i j)) (unite (cutSpan F i t))
      (unite (cutSpan F t j)) (fan p (cutSpan F i t)) []
pt_derive bracketPiece
theorem bracket_stream (p : Rat) (F : Nat → List (Mask n)) (b : Nat → Bool) (k i j : Nat) :
    stream b 1 (fun a => decide (j ≤ a+10)) (bracketPiece p F j) k i =
      bracket p F b k i j := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [stream_cons,bracket]
    by_cases h : j ≤ i+10
    · simp [advance,h,bracketPiece]
    simp only [advance,decide_eq_true_iff,if_neg h,bracketPiece]
    cases seekGate b (i+1) with
    | none => rfl
    | some t => simp [ih,forkAt]
pt_via Strata.bracket using bracket_stream
end ConstrainedForest.PT
