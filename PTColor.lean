import PTAfterPaths
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A low-degree deletion order followed by reverse reinsertion in a finite color table. Neither the color function nor the input map is enumerated on its full type. -/
open Pointing
namespace PaintList
variable {α : Type} [DecidableEq α] (f : α → α)
abbrev Order (α : Type) := List (List α × α)
abbrev Table (α : Type) := List (α × Nat)
def step (W : List α) := (light f W).elim W (fun a => W.erase a)
def emit (W : List α) := (light f W).elim [] (fun a => [(W,a)])
def order (k : Nat) (W : List α) := Trace.output (step f) (emit f) W k
def get (t : Table α) (x : α) := (t.find? fun z => decide (x=z.1)).elim 0 Prod.snd

def insertColor (p : List α × α) (t : Table α) : Table α :=
  (p.2,third (get t (f p.2)) (get t ((inbound f p.1 p.2).headD p.2)))::t
def table (s : Order α) := s.foldr (insertColor f) []

pt_derive step
pt_derive emit
pt_derive get
pt_derive insertColor

theorem shrinking (W : List α) (k : Nat) : (Trace.state (step f) W k).Sublist W := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [Trace.state]
    apply List.Sublist.trans _ ih
    rw [step]
    cases light f _ with
    | none => exact .refl _
    | some a => exact List.erase_sublist

theorem space (s : Order α) :
    (table f s).length ≤ s.length ∧ ∀ z ∈ table f s, z.1 ∈ s.map Prod.snd ∧ z.2 ≤ 2 := by
  induction s with
  | nil => simp [table]
  | cons p s ih =>
    change (insertColor f p (table f s)).length ≤ s.length+1 ∧
      ∀ z ∈ insertColor f p (table f s), z.1 ∈ p.2 :: s.map Prod.snd ∧ z.2 ≤ 2
    refine ⟨Nat.succ_le_succ ih.1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨List.mem_cons_self, (third_spec _ _).1⟩
    exact ⟨List.mem_cons_of_mem _ (ih.2 z hz).1, (ih.2 z hz).2⟩

theorem read_step (W : List α) (a : α) (t : Table α) :
    get (insertColor f (W,a) t) = putBack f W (get t) a := by
  funext x
  by_cases h : x=a <;> simp [get,insertColor,putBack,h]

theorem exactPaint (k : Nat) (W : List α) :
    get (table f (order f k W)) = paint f k W := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    rw [paint]
    cases h : light f W with
    | none =>
      have e : order f (k+1) W = [] :=
        (Trace.stop (s:=W) (next:=step f) (send:=emit f)
          (by simp [step,h]) (by simp [emit,h]) _).1
      rw [e]
      rfl
    | some a =>
      have e : order f (k+1) W = (W,a)::order f k (W.erase a) := by
        unfold order
        rw [Trace.succ]
        simp [step,emit,h]
      rw [e]
      change get (insertColor f (W,a) (table f (order f k (W.erase a)))) = _
      rw [read_step,ih]
end PaintList

open PaintList
section
variable (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (d : ∀ i, DecidableEq (A i)) (f : ∀ i, A i → A i) (hf : Ok (K.arr K) f)
include c hf
theorem orderCost (k : X.dom → Nat) (hk : WI X k)
    (W : ∀ i, List (A i)) (hw : Ok K.seq W) :
    Ok (K.seq.pair K).seq (fun i => @order (A i) (d i) (f i) (k i) (W i)) := by
  let next := fun i => @step (A i) (d i) (f i)
  let out := fun i => @emit (A i) (d i) (f i)
  have hs : Ok (K.seq.arr K.seq) next := by
    intro Y g v hv
    exact Rules.ConstrainedForest.PT.PaintList.step Y _ (K.pre g) (c.pre g) (fun i => d (g i))
      (fun i => f (g i)) (hf.weaken g) v hv
  have ho : Ok (K.seq.arr (K.seq.pair K).seq) out := by
    intro Y g v hv
    exact Rules.ConstrainedForest.PT.PaintList.emit Y _ (K.pre g) (c.pre g) (fun i => d (g i))
      (fun i => f (g i)) (hf.weaken g) v hv
  have hb := (FitsOn.mem c hw).seq (.of_read hw.length)
  have hh := Trace.cost (next:=next) (send:=out) hb hw hk @hs @ho (by
    intro i j _
    have h := @shrinking (A i) (d i) (f i) (W i) j
    exact ⟨h.length_le,fun _ he => h.subset he⟩)
  exact hh.1

theorem tableCost (s : ∀ i, Order (A i)) (hs : Ok (K.seq.pair K).seq s) :
    Ok (K.pair (kNat X)).seq (fun i => @table (A i) (d i) (f i) (s i)) := by
  let L := (K.pair (kNat X)).seq
  let g := fun i => @insertColor (A i) (d i) (f i)
  have hp : Ok ((K.seq.pair K).arr K) (fun _ => Prod.snd) := by
    intro Y u z hz
    exact hz.2
  have hb := ((FitsOn.mem c (Ok.map (p:=fun _ => Prod.snd) hs @hp)).pair
    (FitsOn.nat (.const X 2))).seq (.of_read hs.length)
  have hg : Ok ((K.seq.pair K).arr (L.arr L)) g := by
    apply Ok.lam2
    intro Y u z hz t ht
    exact Rules.ConstrainedForest.PT.PaintList.insertColor Y _ (K.pre u) (c.pre u)
      (fun i => d (u i)) (fun i => f (u i)) (hf.weaken u) z hz t ht
  refine hb.foldr (f:=g) hs (Ok.nil _) @hg ?_
  intro i u v e
  have he := @space (A i) (d i) (f i) v
  refine ⟨Nat.le_trans he.1 (by rw [e,List.length_append]; omega),?_⟩
  intro z hz
  rw [e,List.map_append]
  exact ⟨List.mem_append.mpr (.inr (he.2 z hz).1),(he.2 z hz).2⟩
end

abbrev Rules.ConstrainedForest.PT.PaintList.order := orderCost
abbrev Rules.ConstrainedForest.PT.PaintList.table := tableCost
pt_via Pointing.paint using exactPaint
pt_derive Pointing.thirdSet
end ConstrainedForest.PT
