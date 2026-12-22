import PTPrimitive
/-! Propositional combinations of accessible decisions, and summation of unary counters. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

variable {p q : X.dom → Prop}

theorem Ok.and [dp : ∀ i, Decidable (p i)] [dq : ∀ i, Decidable (q i)]
    (hp : WB X (fun i => decide (p i))) (hq : WB X (fun i => decide (q i))) :
    WB X (fun i => decide (p i ∧ q i)) :=
  decide_iff (b:=fun i => decide (p i) && decide (q i))
    (.two (a:=fun i => decide (p i)) (b:=fun i => decide (q i)) Two.and hp hq) (by simp)
theorem Ok.or [dp : ∀ i, Decidable (p i)] [dq : ∀ i, Decidable (q i)]
    (hp : WB X (fun i => decide (p i))) (hq : WB X (fun i => decide (q i))) :
    WB X (fun i => decide (p i ∨ q i)) :=
  decide_iff (b:=fun i => decide (p i) || decide (q i))
    (.two (a:=fun i => decide (p i)) (b:=fun i => decide (q i)) Two.or hp hq) (by simp)
theorem Ok.not [dp : ∀ i, Decidable (p i)]
    (hp : WB X (fun i => decide (p i))) : WB X (fun i => decide (¬p i)) :=
  decide_iff (b:=fun i => !decide (p i))
    (.one (a:=fun i => decide (p i)) One.not hp) (by simp)

theorem Ok.bne {a b : ∀ i, A i} [q : ∀ i, BEq (A i)] [hq : ∀ i, LawfulBEq (A i)]
    (c : Codec K) (ha : Ok K a) (hb : Ok K b) : WB X (fun i => a i != b i) :=
  Read.one (a:=fun i => a i == b i) One.not (Ok.beq c ha hb)

theorem Ok.finLit {n : X.dom → Nat} (k : Nat) [inst : ∀ i, NeZero (n i)] (h : WI X n) :
    WI X (fun i => (@OfNat.ofNat (Fin (n i)) k (@Fin.instOfNat (n i) (inst i) k)).val) :=
  .two (a:=fun _ => k) (b:=n) Two.nmod (.const _) h

theorem sum_le_tape (xs : List Nat) (m : Nat) :
    (xs.take m).sum + 1 ≤ (arr Word.count xs).size := by
  induction xs generalizing m with
  | nil => simp [Word.size]
  | cons a xs ih =>
    rw [arr_cons,Word.size,Word.size]
    cases m with
    | zero => simp
    | succ m =>
      rw [List.take_succ_cons,List.sum_cons]
      have := ih m
      omega

theorem sum_last_nat (xs : List Nat) (a : Nat) : (xs++[a]).sum=xs.sum+a := by
  induction xs with
  | nil => simp
  | cons b xs ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

theorem Ok.sumNat {xs : X.dom → List Nat} (h : Ok (kNat X).seq xs) :
    WI X (fun i => (xs i).sum) := by
  let s := fun i j => ((xs i).take j).sum
  have hu : Ok (kNat X) (fun i => s i (xs i).length) := by
    refine Ok.iterate (Codec.nat X) s h.length (Limited.size (Codec.nat X).seq h)
      (fun i j _ => sum_le_tape (xs i) j) (Read.const (.count 0)) ?_
    intro Y f j hj hl hs
    have hx : WI Y (fun i => (xs (f i))[j i]'(hl i)) := h.2 f j hj hl
    have hr := Read.two (a:=fun i => s (f i) (j i)) (b:=fun i => (xs (f i))[j i]'(hl i))
      Two.nadd hs hx
    apply hr.change
    intro i
    dsimp only [s]
    rw [prefix_step (hl i),sum_last_nat]
  exact hu.congr fun i => by simp [s]
end ConstrainedForest.PT
