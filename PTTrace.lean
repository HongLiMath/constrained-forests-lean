import PTAfterTables
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A bounded-state transducer can return the entire sequence of emissions. Emitted data do not need a codec. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

namespace Trace
variable {S E : Type}

def state (next : S → S) (s : S) : Nat → S
  | 0 => s
  | j+1 => next (state next s j)

theorem tail (next : S → S) (s : S) (j : Nat) :
    state next s (j+1) = state next (next s) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [state,ih,state.eq_2 next (next s) j]

def output (next : S → S) (send : S → List E) (s : S) (k : Nat) :=
  (List.range k).flatMap (fun j => send (state next s j))

theorem succ (next : S → S) (send : S → List E) (s : S) (k : Nat) :
    output next send s (k+1) = send s ++ output next send (next s) k := by
  simp only [output,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,state.eq_1,tail]

theorem stop {next : S → S} {send : S → List E} {s : S} (h : next s=s) (he : send s=[])
    (k : Nat) : output next send s k = [] ∧ state next s k = s := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih => rw [succ,tail,h,he,List.nil_append]; exact ih

variable {P : ∀ i, A i → Prop} {n : X.dom → Nat} {s : ∀ i, A i} {next : ∀ i, A i → A i}
    {send : ∀ i, A i → List (B i)}

theorem stateCost (hs : FitsOn K P) (h : Ok K s) (hn : WI X n)
    (ht : Ok (K.arr K) next) (hp : ∀ i j, j ≤ n i → P i (state (next i) (s i) j)) :
    Ok K (fun i => state (next i) (s i) (n i)) := by
  refine hs.iterate (fun i => state (next i) (s i)) hn hp h ?_
  intro Y f j _ _ hj
  have ha : Ok (K.pre f) (fun i => next (f i) (state (next (f i)) (s (f i)) (j i))) := ht f _ hj
  exact ha.congr fun i => (state.eq_2 ..).symm

theorem cost (hs : FitsOn K P) (h : Ok K s) (hn : WI X n)
    (ht : Ok (K.arr K) next) (ho : Ok (K.arr L.seq) send)
    (hp : ∀ i j, j ≤ n i → P i (state (next i) (s i) j)) :
    Ok (L.seq.pair K) (fun i =>
      (output (next i) (send i) (s i) (n i),state (next i) (s i) (n i))) := by
  have hw := stateCost (next:=next) hs h hn @ht hp
  let g := fun i (j : Fin (n i)) => send i (state (next i) (s i) j.val)
  have hg : Ok ((kFin X n).arr L.seq) g := by
    apply Ok.lam
    intro Y f j hj
    have hu := stateCost (next:=fun i => next (f i)) (n:=fun i => (j i).val)
      (hs.pre f) (h.weaken f) hj (ht.weaken f) (fun i r hr => hp (f i) r
        (Nat.le_trans hr (Nat.le_of_lt (j i).isLt)))
    exact ho f _ hu
  refine Ok.mk ((Ok.flatMap (p:=g) (Ok.finRange hn) @hg).congr ?_) hw
  intro i
  unfold output
  have he : (List.finRange (n i)).map Fin.val = List.range (n i) := by
    apply List.ext_getElem <;> simp
  rw [← he,List.flatMap_map]
end Trace
end ConstrainedForest.PT
