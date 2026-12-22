import ListSlices
/-! The concatenation of a materialized sequence needs at most as much storage as the nested sequence. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

variable {α : Type} (e : α → Word)
@[simp] theorem arr_nil : arr e [] = .nil := rfl
@[simp] theorem arr_cons (v : α) (s : List α) : arr e (v::s) = .node (e v) (arr e s) := rfl

theorem arr_append_size (s t : List α) :
    (arr e (s++t)).size+1 = (arr e s).size+(arr e t).size := by
  induction s with
  | nil => simp [Word.size,Nat.add_comm]
  | cons a s ih =>
    rw [List.cons_append,arr_cons,arr_cons,Word.size,Word.size]
    omega

theorem arr_take_flat (xss : List (List α)) (n : Nat) :
    (arr e (xss.take n).flatten).size ≤ (arr (arr e) xss).size := by
  induction xss generalizing n with
  | nil => simp [Word.size]
  | cons xs xss ih =>
    rw [arr_cons,Word.size]
    cases n with
    | zero => simp [Word.size]
    | succ j =>
      rw [List.take_succ_cons,List.flatten_cons]
      have := arr_append_size e xs (xss.take j).flatten
      have := ih j
      omega

theorem prefix_step {xs : List α} {j : Nat} (h : j < xs.length) :
    xs.take (j+1)= xs.take j ++ [xs[j]] := by
  induction xs generalizing j with
  | nil => contradiction
  | cons a xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.take_succ_cons,List.take_succ_cons,List.cons_append,List.getElem_cons_succ,ih]

theorem Codec.flatten (c : Codec K) {xss : ∀ i, List (List (A i))}
    (h : Ok K.seq.seq xss) : Ok K.seq (fun i => (xss i).flatten) := by
  let s := fun i j => ((xss i).take j).flatten
  suffices Ok K.seq (fun i => s i (xss i).length) from this.congr fun i => by simp [s]
  refine Ok.iterate c.seq s h.length (Limited.size c.seq.seq h)
    (fun i j _ => arr_take_flat (c.enc i) (xss i) j) ?_ ?_
  · exact (Ok.nil K).congr (fun _ => rfl)
  intro Y f j hj hl hs
  have hv : Ok (K.pre f).seq (fun i => (xss (f i))[j i]'(hl i)) := h.2 f j hj hl
  apply (Ok.append (K:=K.pre f) (xs:=fun i => s (f i) (j i)) hs hv).congr
  intro i
  unfold s
  rw [prefix_step (hl i),List.flatten_append,List.flatten_singleton]
end ConstrainedForest.PT
