import Init
/-! A deterministic oracle language with exact rational scalars and unary counters. A loop must have an independently readable bound for its entire state. Contexts are arbitrary families of inputs, including restricted families. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
inductive Word where
  | nil
  | flag (x : Bool)
  | count (x : Nat)
  | integer (x : Int)
  | frac (x : Rat)
  | node (u v : Word)
  deriving DecidableEq

def rsize (x : Rat) := x.num.natAbs.log2 + x.den.log2 + 4
def Word.size : Word → Nat
  | .nil => 1
  | .flag _ => 2
  | .count n => n+1
  | .integer i => i.natAbs+2
  | .frac r => rsize r
  | .node a b => a.size+b.size+1

def pack : List Word → Word
  | [] => .nil
  | x::xs => .node x (pack xs)

def arr {α : Type} (f : α → Word) (xs : List α) := pack (xs.map f)
def tag (x : Bool) (a : Word) := Word.node (.flag x) a
def packOpt {α : Type} (f : α → Word) : Option α → Word
  | none => tag false .nil
  | some x => tag true (f x)

def packSum {α β : Type} (f : α → Word) (g : β → Word) : Sum α β → Word
  | .inl a => tag true (f a)
  | .inr b => tag false (g b)

structure Scope where
  dom : Type
  input : dom → Word
  oracle : dom → List Bool → Bool

namespace Scope
variable (X : Scope)

def restrict (p : X.dom → Prop) : Scope :=
  ⟨{i // p i}, fun i => X.input i.val,fun i => X.oracle i.val⟩

def extend {A : X.dom → Type} (f : ∀ i, A i → Word) : Scope :=
  ⟨(i : X.dom) × A i, fun i => .node (X.input i.1) (f i.1 i.2), fun i => X.oracle i.1⟩

def columns (k : X.dom → Nat) := X.extend (A:=fun i => Fin (k i)) (fun _ j => .count j.val)

def history (k : X.dom → Nat) (s : X.dom → Nat → Word) :=
  X.extend (A:=fun i => Fin (k i)) (fun i j => .node (.count j.val) (s i j.val))

end Scope

inductive One : {A B : Type} → (A → Word) → (B → Word) → (A → B) → Prop where
  | size : One id Word.count Word.size
  | not : One Word.flag Word.flag Bool.not
  | succ : One Word.count Word.count Nat.succ
  | toInt : One Word.count Word.integer (fun n => (n : Int))
  | toRat : One Word.count Word.frac (fun n => (n : Rat))
  | fromInt : One Word.integer Word.frac (fun i => (i : Rat))
  | fromNat : One Word.integer Word.count Int.toNat
  | neg : One Word.integer Word.integer Neg.neg
  | rneg : One Word.frac Word.frac Neg.neg
  | rinv : One Word.frac Word.frac Inv.inv
  | rfloor : One Word.frac Word.frac (fun q => (q.floor:Rat))
  | numerator : One Word.frac Word.count (fun q => q.num.toNat.log2)
  | denominator : One Word.frac Word.count (fun q => q.den.log2)
  | exp : One Word.integer Word.frac (fun j => (2:Rat)^j)
  | units : One (arr Word.frac) Word.frac List.sum
  | product : One (arr Word.frac) Word.frac (List.foldr (· * ·) 1)
  | len : One pack Word.count List.length

inductive Two : {A B C : Type} → (A → Word) → (B → Word) → (C → Word) → (A → B → C) → Prop where
  | and : Two Word.flag Word.flag Word.flag Bool.and
  | or : Two Word.flag Word.flag Word.flag Bool.or
  | nadd : Two Word.count Word.count Word.count (· + ·)
  | nsub : Two Word.count Word.count Word.count (· - ·)
  | nmul : Two Word.count Word.count Word.count (· * ·)
  | ndiv : Two Word.count Word.count Word.count (· / ·)
  | nmod : Two Word.count Word.count Word.count (· % ·)
  | nmin : Two Word.count Word.count Word.count min
  | nmax : Two Word.count Word.count Word.count max
  | nlt : Two Word.count Word.count Word.flag (fun a b => decide (a < b))
  | nle : Two Word.count Word.count Word.flag (fun a b => decide (a ≤ b))
  | iadd : Two Word.integer Word.integer Word.integer (· + ·)
  | isub : Two Word.integer Word.integer Word.integer (· - ·)
  | imod : Two Word.integer Word.integer Word.integer (· % ·)
  | radd : Two Word.frac Word.frac Word.frac (· + ·)
  | rsub : Two Word.frac Word.frac Word.frac (· - ·)
  | rmul : Two Word.frac Word.frac Word.frac (· * ·)
  | rdiv : Two Word.frac Word.frac Word.frac (· / ·)
  | rlt : Two Word.frac Word.frac Word.flag (fun a b => decide (a < b))
  | rle : Two Word.frac Word.frac Word.flag (fun a b => decide (a ≤ b))
  | rpow : Two Word.frac Word.count Word.frac (· ^ ·)
  | bounded : Two Word.frac Word.count Word.count (fun a k => min a.floor.toNat k)
  | equal : Two id id Word.flag (fun a b => decide (a=b))
  | index : Two pack Word.count id (fun xs i => xs[i]?.getD .nil)
end ConstrainedForest.PT
