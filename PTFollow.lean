import PTFour
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A state of the path walk consists of a shrinking list and one optional current vertex. -/
open FG
namespace Follow
variable {α : Type}
abbrev State (α : Type) := List α × Option α
def send (s : State α) := s.2.elim [] (fun v => [v])
variable [DecidableEq α] (T : Graph α)
def step (s : State α) : State α :=
  s.2.elim s (fun v => (without s.1 v, depart T s.1 v))

pt_derive step
pt_derive send

theorem trace (k : Nat) (U : List α) (v : α) :
    Trace.output (step T) send (U,some v) k = followFrom T k U v := by
  induction k generalizing U v with
  | zero => rfl
  | succ k ih =>
    rw [Trace.succ,followFrom]
    have h : step T (U,some v) = (without U v, depart T U v) := rfl
    rw [h]
    cases e : depart T U v with
    | none =>
      rw [(Trace.stop (next:=step T) (send:=send) (s:=(without U v,none)) rfl rfl k).1]
      rfl
    | some a => rw [ih]; rfl

theorem space (k : Nat) (U : List α) (v : α) :
    let s := Trace.state (step T) (U,some v) k
    (s.1.length ≤ U.length ∧ ∀ a ∈ s.1, a ∈ U) ∧ (∀ a, s.2=some a → a ∈ v::U) := by
  induction k with
  | zero => simp [Trace.state]
  | succ k ih =>
    let s := Trace.state (step T) (U,some v) k
    have hu : s.1.length ≤ U.length ∧ ∀ a ∈ s.1, a ∈ U := ih.1
    change ((step T s).1.length ≤ U.length ∧ ∀ a ∈ (step T s).1, a ∈ U) ∧
      ∀ a, (step T s).2=some a → a ∈ v::U
    rw [step]
    cases e : s.2 with
    | none => exact ih
    | some a =>
      refine ⟨⟨Nat.le_trans (List.length_filter_le _ _) hu.1,
        fun _ h => hu.2 _ (List.mem_filter.mp h).1⟩,?_⟩
      intro b hb
      have he : b ∈ without s.1 a := List.mem_of_find?_eq_some hb
      exact List.mem_cons_of_mem _ (hu.2 _ (List.mem_filter.mp he).1)
end Follow

open Follow
theorem followCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (d : ∀ i, DecidableEq (A i)) (T : ∀ i, Graph (A i)) (ht : Ok (kGraph K) T)
    (k : X.dom → Nat) (hk : WI X k) (U : ∀ i, List (A i)) (hu : Ok K.seq U)
    (v : ∀ i, A i) (hv : Ok K v) :
    Ok K.seq (fun i => @followFrom (A i) (d i) (T i) (k i) (U i) (v i)) := by
  let L := K.seq.pair K.opt
  let next := fun i => @step (A i) (d i) (T i)
  let out := fun i => @send (A i)
  have hf := ((FitsOn.mem c hu).seq (.of_read hu.length)).pair (FitsOn.mem c (Ok.cons hv hu)).opt
  have h0 := Ok.mk hu (Ok.some hv)
  have hs : Ok (L.arr L) next := by
    intro Y g s h
    exact Rules.ConstrainedForest.PT.Follow.step Y _ (K.pre g) (c.pre g) (fun i => d (g i))
      _ (ht.weaken g) s h
  have ho : Ok (L.arr K.seq) out := by
    intro Y g s h
    exact Rules.ConstrainedForest.PT.Follow.send Y _ (K.pre g) s h
  have hh := Trace.cost (next:=next) (send:=out) hf h0 hk @hs @ho
    (fun i j _ => @space (A i) (d i) (T i) j (U i) (v i))
  exact hh.fst.congr fun i => @trace (A i) (d i) (T i) (k i) (U i) (v i)

abbrev Rules.ConstrainedForest.FG.followFrom := followCost
end ConstrainedForest.PT
