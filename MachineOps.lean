import TapeLanguage
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! First-order instruction set for the oracle evaluator. Every opcode has a total, deterministic action on raw words. Higher-order functions, types and mathematical oracles cannot be inserted as instructions. -/
namespace Word
def asBool : Word → Bool
  | .flag x => x
  | _ => false
def asNat : Word → Nat
  | .count n => n
  | _ => 0
def asInt : Word → Int
  | .integer i => i
  | _ => 0
def asRat : Word → Rat
  | .frac r => r
  | _ => 0
def items : Word → List Word
  | .node a b => a::b.items
  | _ => []
def bits (w : Word) := w.items.map asBool
def numbers (w : Word) := w.items.map asRat
def left : Word → Word
  | .node a _ => a
  | _ => .nil
def right : Word → Word
  | .node _ b => b
  | _ => .nil

theorem items_pack (s : List Word) : (pack s).items=s := by
  induction s <;> simp [pack,items, *]
theorem bits_arr (s : List Bool) : (arr flag s).bits=s := by
  simp [arr,bits,items_pack,List.map_map,Function.comp_def,asBool]
theorem numbers_arr (s : List Rat) : (arr frac s).numbers=s := by
  simp [arr,numbers,items_pack,List.map_map,Function.comp_def,asRat]
end Word

inductive Unary where
  | size | not | succ | toInt | toRat | fromInt | fromNat | neg
  | rneg | rinv | rfloor | numerator | denominator | exp | units | product | len

def Unary.act (u : Unary) (w : Word) : Word :=
  match u with
  | .size => .count w.size
  | .not => .flag (!w.asBool)
  | .succ => .count (w.asNat+1)
  | .toInt => .integer w.asNat
  | .toRat => .frac w.asNat
  | .fromInt => .frac w.asInt
  | .fromNat => .count w.asInt.toNat
  | .neg => .integer (-w.asInt)
  | .rneg => .frac (-w.asRat)
  | .rinv => .frac w.asRat⁻¹
  | .rfloor => .frac w.asRat.floor
  | .numerator => .count w.asRat.num.toNat.log2
  | .denominator => .count w.asRat.den.log2
  | .exp => .frac ((2:Rat)^w.asInt)
  | .units => .frac w.numbers.sum
  | .product => .frac (w.numbers.foldr (· * ·) 1)
  | .len => .count w.items.length

inductive Binary where
  | and | or | nadd | nsub | nmul | ndiv | nmod | nmin | nmax | nlt | nle
  | iadd | isub | imod | radd | rsub | rmul | rdiv | rlt | rle | rpow | bounded | equal | index

def Binary.act (u : Binary) (v w : Word) : Word :=
  match u with
  | .and => .flag (v.asBool && w.asBool)
  | .or => .flag (v.asBool || w.asBool)
  | .nadd => .count (v.asNat+w.asNat)
  | .nsub => .count (v.asNat-w.asNat)
  | .nmul => .count (v.asNat*w.asNat)
  | .ndiv => .count (v.asNat/w.asNat)
  | .nmod => .count (v.asNat%w.asNat)
  | .nmin => .count (min v.asNat w.asNat)
  | .nmax => .count (max v.asNat w.asNat)
  | .nlt => .flag (decide (v.asNat<w.asNat))
  | .nle => .flag (decide (v.asNat≤w.asNat))
  | .iadd => .integer (v.asInt+w.asInt)
  | .isub => .integer (v.asInt-w.asInt)
  | .imod => .integer (v.asInt%w.asInt)
  | .radd => .frac (v.asRat+w.asRat)
  | .rsub => .frac (v.asRat-w.asRat)
  | .rmul => .frac (v.asRat*w.asRat)
  | .rdiv => .frac (v.asRat/w.asRat)
  | .rlt => .flag (decide (v.asRat<w.asRat))
  | .rle => .flag (decide (v.asRat≤w.asRat))
  | .rpow => .frac (v.asRat^w.asNat)
  | .bounded => .count (min v.asRat.floor.toNat w.asNat)
  | .equal => .flag (decide (v=w))
  | .index => v.items[w.asNat]?.getD .nil

theorem One.opcode {A B : Type} {c : A → Word} {d : B → Word} {f : A → B} (h : One c d f) :
    ∃ u : Unary, ∀ x, u.act (c x)=d (f x) := by
  cases h with
  | size => exact ⟨.size,fun _ => rfl⟩
  | not => exact ⟨.not,fun _ => rfl⟩
  | succ => exact ⟨.succ,fun _ => rfl⟩
  | toInt => exact ⟨.toInt,fun _ => rfl⟩
  | toRat => exact ⟨.toRat,fun _ => rfl⟩
  | fromInt => exact ⟨.fromInt,fun _ => rfl⟩
  | fromNat => exact ⟨.fromNat,fun _ => rfl⟩
  | neg => exact ⟨.neg,fun _ => rfl⟩
  | rneg => exact ⟨.rneg,fun _ => rfl⟩
  | rinv => exact ⟨.rinv,fun _ => rfl⟩
  | rfloor => exact ⟨.rfloor,fun _ => rfl⟩
  | numerator => exact ⟨.numerator,fun _ => rfl⟩
  | denominator => exact ⟨.denominator,fun _ => rfl⟩
  | exp => exact ⟨.exp,fun _ => rfl⟩
  | units => exact ⟨.units,fun x => by simp only [Unary.act,Word.numbers_arr]⟩
  | product => exact ⟨.product,fun x => by simp only [Unary.act,Word.numbers_arr]⟩
  | len => exact ⟨.len,fun x => by simp only [Unary.act,Word.items_pack]⟩

theorem Two.opcode {A B C : Type} {c : A → Word} {d : B → Word} {e : C → Word}
    {f : A → B → C} (h : Two c d e f) :
    ∃ u : Binary, ∀ x y, u.act (c x) (d y)=e (f x y) := by
  cases h with
  | and => exact ⟨.and,fun _ _ => rfl⟩
  | or => exact ⟨.or,fun _ _ => rfl⟩
  | nadd => exact ⟨.nadd,fun _ _ => rfl⟩
  | nsub => exact ⟨.nsub,fun _ _ => rfl⟩
  | nmul => exact ⟨.nmul,fun _ _ => rfl⟩
  | ndiv => exact ⟨.ndiv,fun _ _ => rfl⟩
  | nmod => exact ⟨.nmod,fun _ _ => rfl⟩
  | nmin => exact ⟨.nmin,fun _ _ => rfl⟩
  | nmax => exact ⟨.nmax,fun _ _ => rfl⟩
  | nlt => exact ⟨.nlt,fun _ _ => rfl⟩
  | nle => exact ⟨.nle,fun _ _ => rfl⟩
  | iadd => exact ⟨.iadd,fun _ _ => rfl⟩
  | isub => exact ⟨.isub,fun _ _ => rfl⟩
  | imod => exact ⟨.imod,fun _ _ => rfl⟩
  | radd => exact ⟨.radd,fun _ _ => rfl⟩
  | rsub => exact ⟨.rsub,fun _ _ => rfl⟩
  | rmul => exact ⟨.rmul,fun _ _ => rfl⟩
  | rdiv => exact ⟨.rdiv,fun _ _ => rfl⟩
  | rlt => exact ⟨.rlt,fun _ _ => rfl⟩
  | rle => exact ⟨.rle,fun _ _ => rfl⟩
  | rpow => exact ⟨.rpow,fun _ _ => rfl⟩
  | bounded => exact ⟨.bounded,fun _ _ => rfl⟩
  | equal => exact ⟨.equal,fun _ _ => rfl⟩
  | index => exact ⟨.index,fun x y => by simp only [Binary.act,Word.items_pack,Word.asNat,id]⟩
end ConstrainedForest.PT
