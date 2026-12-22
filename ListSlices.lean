import LimitedRecursion
/-! Random access to sublists and shifts. The selectors only compute indices that are in range. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

namespace Ok
variable {xs : ∀ i, List (A i)} {n : X.dom → Nat}
theorem take (h : Ok K.seq xs) (hn : WI X n) :
    Ok K.seq (fun i => (xs i).take (n i)) := by
  apply Ok.seq
  · simp only [List.length_take]
    exact Read.two (a:=n) (b:=fun i => (xs i).length) Two.nmin hn h.length
  intro Y f j hj he
  have hu : ∀ i, j i < (xs (f i)).length :=
    fun i => Nat.lt_of_lt_of_le (he i) (List.length_take_le' ..)
  have hh : Ok (K.pre f) (fun i => (xs (f i))[j i]'(hu i)) := h.2 f j hj hu
  exact hh.congr fun _ => by simp

theorem drop (h : Ok K.seq xs) (hn : WI X n) :
    Ok K.seq (fun i => (xs i).drop (n i)) := by
  apply Ok.seq
  · simp only [List.length_drop]
    exact Read.two (a:=fun i => (xs i).length) (b:=n) Two.nsub h.length hn
  intro Y f j hj he
  let m := fun i => n (f i)+j i
  have hm : WI Y m := Read.two (a:=fun i => n (f i)) (b:=j) Two.nadd (hn.pull f) hj
  have hu : ∀ i, m i < (xs (f i)).length := by
    intro i
    have := he i
    rw [List.length_drop] at this
    unfold m
    omega
  have hh : Ok (K.pre f) (fun i => (xs (f i))[m i]'(hu i)) := h.2 f m hm hu
  exact hh.congr fun _ => by simp [m]

theorem reverse (h : Ok K.seq xs) : Ok K.seq (fun i => (xs i).reverse) := by
  apply Ok.seq
  · simpa using h.length
  intro Y f j hj he
  let m := fun i => (xs (f i)).length-1-j i
  have hm : WI Y m :=
    Read.two (a:=fun i => (xs (f i)).length-1) (b:=j) Two.nsub
      (.two (a:=fun i => (xs (f i)).length) (b:=fun _ => 1) Two.nsub (h.length.pull f) (.const _)) hj
  have hu : ∀ i, m i < (xs (f i)).length := by
    intro i
    have := he i
    rw [List.length_reverse] at this
    unfold m
    omega
  have hh : Ok (K.pre f) (fun i => (xs (f i))[m i]'(hu i)) := h.2 f m hm hu
  exact hh.congr fun _ => by simp [m,List.getElem_reverse]

theorem replicate {a : ∀ i, A i} (hn : WI X n) (h : Ok K a) :
    Ok K.seq (fun i => List.replicate (n i) (a i)) := by
  apply Ok.seq
  · simpa using hn
  intro Y f _ _ _
  exact (h.weaken f).congr fun _ => by simp

theorem tail (h : Ok K.seq xs) : Ok K.seq (fun i => (xs i).tail) :=
  (Ok.drop (n:=fun _ => 1) h (.const _)).congr fun i => by cases xs i <;> rfl

theorem isEmpty (h : Ok K.seq xs) : Ok (kBool X) (fun i => (xs i).isEmpty) := by
  have he := Read.two (a:=fun i => (xs i).length) (b:=fun _ => 1) Two.nlt h.length (.const _)
  exact he.change fun i => by dsimp; cases xs i <;> simp
end Ok
end ConstrainedForest.PT
