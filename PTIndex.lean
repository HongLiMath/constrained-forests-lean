import PTAfterGraph
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Indexing and removal of a first occurrence, with an explicit linear bound on the counter. -/
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

theorem Ok.npow {n : X.dom → Nat} (k : Nat) (h : WI X n) :
    WI X (fun i => n i^k) := by
  induction k with
  | zero => simp; exact .const _
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact Read.two (a:=fun i => n i^k) (b:=n) Two.nmul ih h

def position {α : Type} (p : α → Bool) (xs : List α) :=
  xs.foldr (fun y t => if p y then 0 else t+1) 0

theorem position_le {α : Type} (p : α → Bool) (xs : List α) : position p xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    change (if p a then 0 else position p xs+1) ≤ xs.length+1
    split <;> omega

theorem Rules.ConstrainedForest.PT.position (X : Scope) (A : X.dom → Type) (K : Kind X A)
    (p : ∀ i, A i → Bool) (hp : Ok (K.arr (kBool X)) p) (xs : ∀ i, List (A i)) (h : Ok K.seq xs) :
    WI X (fun i => position (p i) (xs i)) := by
  let f := fun i x (t : Nat) => if p i x then 0 else t+1
  have hf : Ok (K.arr ((kNat X).arr (kNat X))) f := by
    apply Ok.lam
    intro Y g a ha
    have hb : WB Y (fun i => p (g i) (a i)) := hp g a ha
    intro Z u t ht
    exact Ok.guard (K:=kNat Z) (b:=fun i => p (g (u i)) (a (u i))) (hb.pull u)
      (a:=fun _ => 0) (c:=fun i => t i+1) (Read.const _) (Read.one (a:=t) One.succ ht)
  apply Ok.foldr (L:=kNat X) (f:=f) (z:=fun _ => 0) (Codec.nat X)
    ((Limited.of_read h.length).add (.const X 1)) _ h (Read.const _) @hf
  intro i t s e
  change _root_.ConstrainedForest.PT.position (p i) s+1 ≤ (xs i).length+1
  rw [e,List.length_append]
  have := position_le (p i) s
  omega

def firstErase {α : Type} (p : α → Bool) (xs : List α) :=
  (xs.take (position p xs)) ++ (xs.drop (position p xs + 1))

pt_derive firstErase

theorem firstErase_eq {α : Type} [BEq α] (x : α) (xs : List α) :
    firstErase (fun a => a == x) xs = xs.erase x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold firstErase position at *
    rw [List.foldr_cons,List.erase_cons]
    cases h : a == x <;> simp [h,ih]

theorem Ok.erase {xs : ∀ i, List (A i)} {x : ∀ i, A i}
    [q : ∀ i, BEq (A i)] [hq : ∀ i, LawfulBEq (A i)] (c : Codec K) (h : Ok K.seq xs) (hx : Ok K x) :
    Ok K.seq (fun i => (xs i).erase (x i)) := by
  have ht : Ok (K.arr (kBool X)) (fun i a => a == x i) := by
    apply Ok.lam
    intro Y g a ha
    exact Ok.beq (q:=fun i => q (g i)) (hq:=fun i => hq (g i)) (c.pre g) ha (hx.weaken g)
  exact (Rules.ConstrainedForest.PT.firstErase X A K _ @ht xs h).congr (fun i => firstErase_eq _ _)

theorem positionSpot {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    position (fun a => decide (x=a)) xs = FG.spot x xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold position at *
    rw [List.foldr_cons,FG.spot,ih]
    simp

pt_via FG.spot using positionSpot
end ConstrainedForest.PT
