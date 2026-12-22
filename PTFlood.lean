import PTAfterGrowth
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Flooding with an arbitrary initial cut. A list of the vertices added represents the changing membership predicate. -/
open FG
namespace Flood
variable {α : Type} [DecidableEq α] (G : Graph α) (X : BSet α)
def marked (s : List α) : BSet α := fun v => X v || decide (v ∈ s)
def cross (s : List α) := G.find? (straddles (marked X s))
def advance (s : List α) := (cross G X s).elim s (fun e => far (marked X s) e::s)
def emit (s : List α) : Graph α := (cross G X s).elim [] (fun e => [e])
def history (k : Nat) :=
  (Trace.output (advance G X) (emit G X) [] k,Trace.state (advance G X) [] k)
def endpoints (G : Graph α) := G.map Prod.fst ++ G.map Prod.snd

pt_derive marked
pt_derive cross
pt_derive advance
pt_derive emit
pt_derive endpoints

theorem run (k : Nat) (s : List α) :
    (marked X (Trace.state (advance G X) s k), Trace.output (advance G X) (emit G X) s k) =
      FG.flood G k (marked X s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [FG.flood]
    cases e : G.find? (straddles (marked X s)) with
    | none =>
      have h := Trace.stop (next:=advance G X) (send:=emit G X) (s:=s)
        (by simp [advance,cross,e]) (by simp [emit,cross,e]) (k+1)
      rw [h.1,h.2]
    | some a =>
      rw [Trace.tail,Trace.succ]
      have hn : marked X (advance G X s) = raised (marked X s) (far (marked X s) a) := by
        have he : advance G X s = far (marked X s) a::s := by simp [advance,cross,e]
        rw [he]
        funext u
        simp [marked,raised,Bool.or_assoc,Bool.or_comm]
      have ho : emit G X s=[a] := by simp [emit,cross,e]
      rw [ho]
      dsimp only
      rw [← hn,← ih]
      rfl

theorem exactRun (G : Graph α) (k : Nat) (X : BSet α) :
    (let t := history G X k; (marked X t.2,t.1)) = FG.flood G k X := by
  have he := run G X k []
  have hz : marked X [] = X := by funext u; simp [marked]
  rw [hz] at he
  exact he

theorem space (k : Nat) :
    let s := Trace.state (advance G X) [] k
    s.length ≤ k ∧ ∀ x ∈ s, x ∈ endpoints G := by
  induction k with
  | zero => simp [Trace.state]
  | succ k ih =>
    let s := Trace.state (advance G X) [] k
    change (advance G X s).length ≤ k+1 ∧ ∀ x ∈ advance G X s, x ∈ endpoints G
    rw [advance]
    cases e : cross G X s with
    | none => exact ⟨Nat.le.step ih.1,ih.2⟩
    | some a =>
      have ha : a ∈ G := List.mem_of_find?_eq_some e
      refine ⟨Nat.succ_le_succ ih.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · unfold far
        split
        · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))
        exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))
      exact ih.2 x hx
end Flood

noncomputable abbrev kGraph {X : Scope} {A : X.dom → Type} (K : Kind X A) := (K.pair K).seq
open Flood

theorem floodCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (d : ∀ i, DecidableEq (A i)) (G : ∀ i, Graph (A i)) (hg : Ok (kGraph K) G)
    (U : ∀ i, BSet (A i)) (hu : Ok (K.arr (kBool X)) U)
    (k : X.dom → Nat) (hk : WI X k) :
    Ok ((kGraph K).pair K.seq) (fun i => @history (A i) (d i) (G i) (U i) (k i)) := by
  have hf := (FitsOn.mem c (Rules.ConstrainedForest.PT.Flood.endpoints X A K G hg)).seq
    (.of_read hk)
  let next := fun i => @advance (A i) (d i) (G i) (U i)
  let send := fun i => @emit (A i) (d i) (G i) (U i)
  have ht : Ok (K.seq.arr K.seq) next := by
    intro Y f s hs
    exact Rules.ConstrainedForest.PT.Flood.advance Y _ (K.pre f) (c.pre f)
      (fun i => d (f i)) _ (hg.weaken f) (fun i => U (f i)) (hu.weaken f) s hs
  have ho : Ok (K.seq.arr (kGraph K)) send := by
    intro Y f s hs
    exact Rules.ConstrainedForest.PT.Flood.emit Y _ (K.pre f) (c.pre f)
      (fun i => d (f i)) _ (hg.weaken f) (fun i => U (f i)) (hu.weaken f) s hs
  refine Trace.cost (L:=K.pair K) (next:=next) (send:=send) hf (Ok.nil K) hk @ht @ho ?_
  intro i j hj
  have hr := @Flood.space (A i) (d i) (G i) (U i) j
  exact ⟨Nat.le_trans hr.1 hj,hr.2⟩

abbrev Rules.ConstrainedForest.PT.Flood.history := floodCost
pt_via FG.flood using exactRun
pt_derive FG.sprout
pt_derive FG.spanning
pt_derive FG.linked
pt_derive FG.safeTest
pt_derive FG.safeEdges
pt_derive FG.localSpan
pt_derive FG.shape
pt_derive FG.better
pt_derive FG.improve
pt_derive FG.shore
pt_derive FG.code
pt_via FG.colorSet using colorsTest
end ConstrainedForest.PT
