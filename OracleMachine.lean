import MachineOps
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A first-order evaluator for finite programs with value queries. Work is metered by the size of the operands and result at every operation. The tariff degree is arbitrary, so even fixed polynomial bit-cost implementations of the primitives are covered. Loops explicitly check their storage budget on every state, including the initial one. -/
abbrev Oracle := List Bool → Bool

inductive Program where
  | input
  | lit (w : Word)
  | comp (p q : Program)
  | left (p : Program)
  | right (p : Program)
  | pair (p q : Program)
  | unary (u : Unary) (p : Program)
  | binary (u : Binary) (p q : Program)
  | query (p : Program)
  | branch (p yes no : Program)
  | tab (len body : Program)
  | loop (len budget init step : Program)

def fee (d n : Nat) := n+1+(n+1)^d

structure Bill where
  out : Word
  work : Nat

namespace Bill
def make (d : Nat) (w : Word) (operands spent : Nat) : Bill :=
  ⟨w,spent+fee d (operands+w.size)⟩

def plus (a : Bill) (n : Nat) : Bill := ⟨a.out,a.work+n⟩
def map (d : Nat) (f : Word → Word) (a : Bill) :=
  make d (f a.out) a.out.size a.work
def join (d : Nat) (f : Word → Word → Word) (a b : Bill) :=
  make d (f a.out b.out) (a.out.size+b.out.size) (a.work+b.work)

def row (d : Nat) (x : Word) (body : Word → Bill) (j : Nat) :=
  let u := Word.node x (.count j)
  (body u).plus (fee d u.size)

def bundle (d : Nat) (x : Word) (n : Bill) (body : Word → Bill) :=
  let t := List.ofFn (fun j : Fin n.out.asNat => row d x body j.val)
  make d (pack (t.map out)) (x.size+n.out.size) (n.work+(t.map work).sum)

def trim (b : Nat) (w : Word) : Word := if w.size ≤ b then w else .nil
def keep (d b : Nat) (a : Bill) := make d (trim b a.out) (b+a.out.size) a.work
def scan (d : Nat) (x : Word) (b : Nat) (a : Bill) (step : Word → Bill) : Nat → Bill
  | 0 => keep d b a
  | j+1 =>
    let r := scan d x b a step j
    let u := Word.node x (.node (.count j) r.out)
    (keep d b (step u)).plus (r.work+fee d u.size)

def repeatBounded (d : Nat) (x : Word) (n b a : Bill) (step : Word → Bill) :=
  (scan d x b.out.asNat a step n.out.asNat).plus (n.work+b.work)
end Bill

def Program.run (d : Nat) (ω : Oracle) : Program → Word → Bill
  | .input, x => .make d x 0 0
  | .lit w, _ => .make d w 0 0
  | .comp p q, x =>
    let a := run d ω p x
    (run d ω q a.out).plus a.work
  | .left p, x => .map d Word.left (run d ω p x)
  | .right p, x => .map d Word.right (run d ω p x)
  | .pair p q, x => .join d Word.node (run d ω p x) (run d ω q x)
  | .unary u p, x => .map d u.act (run d ω p x)
  | .binary u p q, x => .join d u.act (run d ω p x) (run d ω q x)
  | .query p, x => .map d (fun v => .flag (ω v.bits)) (run d ω p x)
  | .branch p yes no, x =>
    let a := run d ω p x
    (if a.out.asBool then run d ω yes x else run d ω no x).plus a.work
  | .tab len body, x => .bundle d x (run d ω len x) (run d ω body)
  | .loop len budget init step, x =>
    .repeatBounded d x (run d ω len x) (run d ω budget x) (run d ω init x) (run d ω step)

def Realizes (p : Program) (X : Scope) (z : X.dom → Word) :=
  ∀ d i, (p.run d (X.oracle i) (X.input i)).out = z i
end ConstrainedForest.PT
