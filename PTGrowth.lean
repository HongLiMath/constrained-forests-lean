import PTTrace
import PTGrid
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Exact growth events. Each residual update doubles a common denominator at most once and adds at most three bits of numerator height. These bounds hold without validity assumptions on the state. -/
noncomputable abbrev kEvent := Shape.ConstrainedForest.Instance.Event
noncomputable abbrev kState := Shape.ConstrainedForest.Instance.EventState

namespace Growth
variable (I : Instance) (M : I.Edges)

def advance (s : I.EventState) :=
  if I.test s.F then s else (s.choose M).elim s (fun e => s.after e)
def emit (s : I.EventState) : I.History :=
  if I.test s.F then [] else (s.choose M).elim [] (fun e => [⟨s,e⟩])

pt_derive advance
pt_derive emit

theorem trace (k : Nat) (s : I.EventState) :
    (Trace.output (advance I M) (emit I M) s k, Trace.state (advance I M) s k) =
      I.simulate M k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Instance.simulate]
    split
    next h =>
      have he := Trace.stop (next:=advance I M) (send:=emit I M) (s:=s)
        (by simp [advance,h]) (by simp [emit,h]) (k+1)
      rw [he.1,he.2]
    next h =>
      cases e : s.choose M with
      | none =>
        have he := Trace.stop (next:=advance I M) (send:=emit I M) (s:=s)
          (by simp [advance,h,e]) (by simp [emit,h,e]) (k+1)
        rw [he.1,he.2]
      | some a =>
        have hn : advance I M s=s.after a := by simp [advance,h,e]
        have ho : emit I M s=[⟨s,a⟩] := by simp [emit,h,e]
        rw [Trace.succ,Trace.tail,hn,ho]
        dsimp only
        rw [← ih]
        rfl

def base (s : I.EventState) := (arr Word.frac (List.ofFn s.d)).size

theorem growthGrid (s : I.EventState) (k : Nat) :
    ∃ d, Scale d (base I s+3*k) ∧
      ∀ e, OnGrid d (base I s+3*k) ((Trace.state (advance I M) s k).d e) := by
  induction k with
  | zero =>
    obtain ⟨d,hd,h⟩ := GridFor.arr (List.ofFn s.d)
    exact ⟨d,hd,fun e => h _ (List.mem_ofFn.mpr ⟨e,rfl⟩)⟩
  | succ k ih =>
    obtain ⟨d,hd,hg⟩ := ih
    let u := Trace.state (advance I M) s k
    rw [Nat.mul_succ,← Nat.add_assoc,Trace.state]
    have ht : Scale (d*2) (base I s + 3*k+3) := (hd.mul Scale.two).mono (by omega)
    refine ⟨d*2,ht,?_⟩
    intro e
    have hu : OnGrid (d*2) (base I s+3*k+3) (u.d e) :=
      ((hg e).enlarge Scale.two).mono (by omega)
    change OnGrid _ _ ((advance I M u).d e)
    rw [advance]
    split
    · exact hu
    cases hc : u.choose M with
    | none => exact hu
    | some a =>
      exact (hg e).adjust (hg a) (I.rate_cases u.B a) (I.rate_cases u.B e)
end Growth

open Growth

theorem simulateCost (X : Scope) (I : X.dom → Instance) (hi : Ok (kInst X) I)
    (M : ∀ i, (I i).Edges) (hm : Ok (kEdges X I) M)
    (k : X.dom → Nat) (hk : WI X k)
    (s : ∀ i, (I i).EventState) (hs : Ok (kState X I) s) :
    Ok ((kEvent X I).seq.pair (kState X I)) (fun i => (I i).simulate (M i) (k i) (s i)) := by
  let m := fun i => (I i).m
  have he : WI X m := hi.2.1
  let nc := fun i => Growth.base (I i) (s i) + 3*k i
  have hn : Limited X nc :=
    (Limited.size ((Codec.rat X).fn he) (a:=fun i => (s i).d) hs.2).add
      ((Limited.const X 3).mul (.of_read hk))
  have hp : FitsOn (kState X I) (fun i t => ∀ e, ∃ d, Scale d (nc i) ∧ OnGrid d (nc i) (t.d e)) := by
    have hf := ((Fits.mask he).on.pair ((FitsOn.grid hn).fn he)).field
      (B:=fun i => (I i).EventState) (fun _ t => (t.F,t.d))
      (by intro i a b h; cases a; cases b; simp_all)
    exact hf.weaken (fun _ _ h => ⟨trivial,h⟩)
  have ht : Ok ((kState X I).arr (kState X I)) (fun i => advance (I i) (M i)) := by
    intro Y f a ha
    exact Rules.ConstrainedForest.PT.Growth.advance Y _ (hi.weaken f) (fun i => M (f i)) (hm.weaken f) a ha
  have ho : Ok ((kState X I).arr (kEvent X I).seq) (fun i => emit (I i) (M i)) := by
    intro Y f a ha
    exact Rules.ConstrainedForest.PT.Growth.emit Y _ (hi.weaken f) (fun i => M (f i)) (hm.weaken f) a ha
  apply Ok.congr _ (fun i => trace (I i) (M i) (k i) (s i))
  refine Trace.cost (next:=fun i => advance (I i) (M i)) (send:=fun i => emit (I i) (M i))
    hp hs hk @ht @ho ?_
  intro i j hj e
  obtain ⟨d,hd,hh⟩ := growthGrid (I i) (M i) (s i) j
  have hle : base (I i) (s i) + 3*j ≤ nc i := by unfold nc; omega
  exact ⟨d,hd.mono hle,(hh e).mono hle⟩

abbrev Rules.ConstrainedForest.Instance.simulate := simulateCost
pt_derive Instance.runGrowth
pt_derive Instance.seed
#print axioms Rules.ConstrainedForest.Instance.runGrowth
end ConstrainedForest.PT
