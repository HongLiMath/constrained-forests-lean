import CellSum
/-! Terminal Kruskal sequence, including ties and zero cost links.
The working partition is materialized at each step. -/
set_option autoImplicit false
namespace ConstrainedForest
namespace Blocks
variable {n : Nat} (B : Blocks (Fin n))
def cache : Blocks (Fin n) where
  cell := tab fun i => tab (B.cell i)
  refl := by simpa only [tab_eq] using B.refl
  congr := by simpa only [tab_eq] using B.congr
@[simp] theorem cache_eq : B.cache = B := by
  unfold cache
  simp only [tab_eq]
end Blocks
namespace Kruskal
abbrev Pt (n : Nat) := Fin n
abbrev Group (n : Nat) := Blocks (Fin n)
abbrev Table (n : Nat) := Fin n → Fin n → Rat
structure Merge (n : Nat) where
  B : Group n
  a : Fin n
  b : Fin n
  p : Rat

variable {n : Nat}
abbrev Log (n : Nat) := List (Merge n)
def start (n : Nat) : Group n := Blocks.byLabel id
def Merge.next (q : Merge n) := q.B.join q.a q.b
def price (qs : Log n) := rs qs Merge.p
def One (P : BSet (Fin n)) (B : Group n) : Prop :=
  ∀ x y, P x = true → P y = true → B.cell x y = true

structure Least (P : BSet (Fin n)) (d : Table n) (q : Merge n) : Prop where
  left : P q.a = true
  right : P q.b = true
  fresh : q.B.cell q.a q.b = false
  fee : q.p = d q.a q.b
  min : ∀ x y, P x = true → P y = true → q.B.cell x y = false → q.p ≤ d x y

inductive Chain (P : BSet (Fin n)) (d : Table n) : Group n → Log n → Prop where
  | stop {B} (h : One P B) : Chain P d B []
  | step {q qs} (h : Least P d q) (tail : Chain P d q.next qs) : Chain P d q.B (q::qs)

def combinations (P : BSet (Fin n)) :=
  let vs := (List.finRange n).filter P
  vs.flatMap fun a => vs.map (fun b => (a,b))

theorem mem_combinations {P : BSet (Fin n)} {a b : Fin n} :
    (a,b) ∈ combinations P ↔ P a = true ∧ P b = true := by
  simp [combinations,mem_all]

def options (P : BSet (Fin n)) (B : Group n) :=
  (combinations P).filter (fun z => !(B.cell z.1 z.2))
theorem options_iff {P : BSet (Fin n)} {a b : Fin n} {B : Group n} :
    (a,b) ∈ options P B ↔ P a = true ∧ P b = true ∧ B.cell a b = false := by
  simp [options,mem_combinations,and_assoc]

def choose (P : BSet (Fin n)) (d : Table n) (B : Group n) :=
  argmin (fun z => d z.1 z.2) (options P B)

theorem choose_least {P : BSet (Fin n)} {d : Table n} {a b : Fin n} {B : Group n}
    (hc : choose P d B = some (a,b)) : Least P d ⟨B,a,b,d a b⟩ := by
  obtain ⟨he,hm⟩ := argmin_spec hc
  obtain ⟨h1,h2,h3⟩ := options_iff.mp he
  exact ⟨h1,h2,h3,rfl,fun x y hx hy hd => hm (x,y) (options_iff.mpr ⟨hx,hy,hd⟩)⟩

theorem choose_end {P : BSet (Fin n)} {d : Table n} {B : Group n}
    (hc : choose P d B = none) : One P B := by
  have he : options P B = [] := argmin_empty.mp hc
  intro a b ha hb
  cases hd : B.cell a b with
  | true => rfl
  | false =>
    have hh := options_iff.mpr ⟨ha,hb,hd⟩
    rw [he] at hh
    contradiction

def loop (P : BSet (Fin n)) (d : Table n) : Nat → Group n → Log n
  | 0, _ => []
  | k+1,B => match choose P d B with
    | none => []
    | some (a,b) => ⟨B,a,b,d a b⟩ :: loop P d k (B.join a b).cache

def run (P : BSet (Fin n)) (d : Table n) := loop P d n (start n)

theorem loop_spec (P : BSet (Fin n)) (d : Table n) {B : Group n} {k : Nat}
    (hk : card (B.onto P) ≤ k) : Chain P d B (loop P d k B) := by
  induction k generalizing B with
  | zero =>
    apply Chain.stop
    intro x y hx _ 
    have hm := mass_positive (B.onto_iff.mpr ⟨x,hx,rfl⟩)
    rw [mass_card,Nat.eq_zero_of_le_zero hk] at hm
    exact False.elim ((by decide +kernel : ¬ (1:Rat) ≤ ((0:Nat):Rat)) hm)
  | succ k ih =>
    rw [loop]
    split
    next hc => exact .stop (choose_end hc)
    next a b hc =>
      have hh := choose_least hc
      have hc' := B.card_join hh.left hh.right hh.fresh
      rw [Blocks.cache_eq]
      exact .step hh (ih (B:=B.join a b) (by dsimp only at hc'; omega))

theorem run_spec (P : BSet (Fin n)) (d : Table n) : Chain P d (start n) (run P d) :=
  loop_spec _ _ (card_le_n _)
end Kruskal
end ConstrainedForest
