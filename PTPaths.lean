import PTFollow
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The path partition keeps a sublist. The edge-exchange search can only introduce the two orientations of supplied edges. -/
open FG
namespace Parts
variable {α : Type} [DecidableEq α] (V : List α) (T : Graph α)
def chosen (u : List α) :=
  (starts V T u).head?.map (fun a => followFrom T u.length u a)
def send (u : List α) := (chosen V T u).elim [] (fun p => [p])
def step (u : List α) := (chosen V T u).elim u (removePath u)
pt_derive chosen
pt_derive send
pt_derive step

theorem trace (k : Nat) (u : List α) :
    Trace.output (step V T) (send V T) u k = partitionPaths V T k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [partitionPaths]
    cases e : starts V T u with
    | nil =>
      exact (Trace.stop (s:=u) (next:=step V T) (send:=send V T)
        (by simp [step,chosen,e]) (by simp [send,chosen,e]) _).1
    | cons a l =>
      rw [Trace.succ,ih]
      simp [send,step,chosen,e]

theorem sub (k : Nat) (u : List α) : (Trace.state (step V T) u k).Sublist u := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    rw [Trace.state]
    apply List.Sublist.trans _ ih
    generalize Trace.state (step V T) u k = s
    rw [step]
    cases chosen V T s with
    | none => exact .refl _
    | some p => exact List.filter_sublist
end Parts

theorem partsCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (d : ∀ i, DecidableEq (A i)) (V : ∀ i, List (A i)) (hv : Ok K.seq V)
    (T : ∀ i, Graph (A i)) (ht : Ok (kGraph K) T)
    (k : X.dom → Nat) (hk : WI X k) (u : ∀ i, List (A i)) (hu : Ok K.seq u) :
    Ok K.seq.seq (fun i => @partitionPaths (A i) (d i) (V i) (T i) (k i) (u i)) := by
  let next := fun i => @Parts.step (A i) (d i) (V i) (T i)
  let out := fun i => @Parts.send (A i) (d i) (V i) (T i)
  have hf := (FitsOn.mem c hu).seq (.of_read hu.length)
  have hs : Ok (K.seq.arr K.seq) next := by
    intro Y g s h
    exact Rules.ConstrainedForest.PT.Parts.step Y _ (K.pre g) (c.pre g) (fun i => d (g i))
      _ (hv.weaken g) _ (ht.weaken g) s h
  have ho : Ok (K.seq.arr K.seq.seq) out := by
    intro Y g s h
    exact Rules.ConstrainedForest.PT.Parts.send Y _ (K.pre g) (c.pre g) (fun i => d (g i))
      _ (hv.weaken g) _ (ht.weaken g) s h
  have hh := Trace.cost (L:=K.seq) (next:=next) (send:=out) hf hu hk @hs @ho (by
    intro i j _
    have h := @Parts.sub (A i) (d i) (V i) (T i) j (u i)
    exact ⟨h.length_le,fun _ ha => h.subset ha⟩)
  exact hh.fst.congr fun i => @Parts.trace (A i) (d i) (V i) (T i) (k i) (u i)

abbrev Rules.ConstrainedForest.FG.partitionPaths := partsCost
pt_derive FG.chains

namespace Climb
variable {α : Type} [DecidableEq α] (V : List α) (G : Graph α)
def step (T : Graph α) := (improve V G T).elim T (fun p => exchange T p.1 p.2)
def ground (G T : Graph α) := T ++ (G ++ G.map Prod.swap)
pt_derive step
pt_derive ground

theorem trace (k : Nat) (T : Graph α) : Trace.state (step V G) T k = climb V G k T := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    rw [climb]
    cases e : improve V G T with
    | none =>
      have he : step V G T = T := by simp [step,e]
      exact (Trace.stop (send:=fun _ => ([] : List α)) he rfl _).2
    | some z =>
      rw [Trace.tail,ih]
      simp [step,e]

theorem space (k : Nat) (T : Graph α) :
    let s := Trace.state (step V G) T k
    s.length ≤ T.length+k ∧ ∀ e ∈ s, e ∈ ground G T := by
  induction k with
  | zero =>
    simp only [Trace.state]
    exact ⟨Nat.le_refl _,fun _ h => List.mem_append.mpr (.inl h)⟩
  | succ k ih =>
    let s := Trace.state (step V G) T k
    change (step V G s).length ≤ T.length+(k+1) ∧ ∀ e ∈ step V G s, e ∈ ground G T
    rw [step]
    cases h : improve V G s with
    | none => exact ⟨Nat.le.step ih.1,ih.2⟩
    | some z =>
      have hm : z ∈ moves G s := List.mem_of_find?_eq_some h
      obtain ⟨a,_,he⟩ := List.mem_flatMap.mp hm
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      refine ⟨Nat.succ_le_succ (Nat.le_trans List.length_erase_le ih.1),?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact List.mem_append.mpr (.inr hb)
      exact ih.2 _ (List.mem_of_mem_erase hx)
end Climb

theorem climbCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (d : ∀ i, DecidableEq (A i)) (V : ∀ i, List (A i)) (hv : Ok K.seq V)
    (G : ∀ i, Graph (A i)) (hg : Ok (kGraph K) G)
    (k : X.dom → Nat) (hk : WI X k) (T : ∀ i, Graph (A i)) (ht : Ok (kGraph K) T) :
    Ok (kGraph K) (fun i => @climb (A i) (d i) (V i) (G i) (k i) (T i)) := by
  let next := fun i => @Climb.step (A i) (d i) (V i) (G i)
  have he := Rules.ConstrainedForest.PT.Climb.ground X A K G hg T ht
  have hf := (FitsOn.mem (c.pair c) he).seq ((Limited.of_read ht.length).add (.of_read hk))
  have hs : Ok ((kGraph K).arr (kGraph K)) next := by
    intro Y g s h
    exact Rules.ConstrainedForest.PT.Climb.step Y _ (K.pre g) (c.pre g) (fun i => d (g i))
      _ (hv.weaken g) _ (hg.weaken g) s h
  have hh := Trace.stateCost (next:=next) hf ht hk @hs (by
    intro i j hj
    have h := @Climb.space (A i) (d i) (V i) (G i) j (T i)
    exact ⟨Nat.le_trans h.1 (Nat.add_le_add_left hj _),h.2⟩)
  exact hh.congr fun i => @Climb.trace (A i) (d i) (V i) (G i) (k i) (T i)

abbrev Rules.ConstrainedForest.FG.climb := climbCost
pt_derive FG.leafTree
#print axioms Rules.ConstrainedForest.FG.leafTree
end ConstrainedForest.PT
