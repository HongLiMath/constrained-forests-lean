import KindTools
/-! All representations used as scratch storage or for equality tests are injective. Their representation and fieldwise access have the same computational content. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

structure Codec (K : Kind X A) where
  enc : ∀ i, A i → Word
  inj : ∀ i (a b : A i), enc i a=enc i b → a=b
  iso : ∀ {Y : Scope} (f : Y ⟶ₚ X) (a : ∀ i, A (f i)),
    Ok (K.pre f) a ↔ Read Y (fun i => enc (f i) (a i))

namespace Codec
def pre (c : Codec K) (f : Y ⟶ₚ X) : Codec (K.pre f) where
  enc i := c.enc (f i)
  inj i := c.inj (f i)
  iso g := c.iso (f ∘ₚ g)

theorem put (c : Codec K) {x : ∀ i, A i} (h : Ok K x) :
    Read X (fun i => c.enc i (x i)) := (c.iso (Map.ident X) x).mp h
theorem unpack (c : Codec K) {x : ∀ i, A i} (h : Read X (fun i => c.enc i (x i))) :
    Ok K x := (c.iso (Map.ident X) x).mpr h

def proc (c : ∀ i, A i → Word) (e : ∀ i (a b : A i), c i a=c i b → a=b) :
    Codec (Kind.data (X:=X) c) := ⟨c,e,fun _ _ => Iff.rfl⟩

def nat (X : Scope) : Codec (kNat X) :=
  proc (fun _ i => .count i) (fun _ _ _ h => Word.count.inj h)
def bool (X : Scope) : Codec (kBool X) :=
  proc (fun _ i => .flag i) (fun _ _ _ h => Word.flag.inj h)
def rat (X : Scope) : Codec (kRat X) :=
  proc (fun _ i => .frac i) (fun _ _ _ h => Word.frac.inj h)
def int (X : Scope) : Codec (kInt X) :=
  proc (fun _ i => .integer i) (fun _ _ _ h => Word.integer.inj h)
def fin (X : Scope) (n : X.dom → Nat) : Codec (kFin X n) :=
  proc (X:=X) (A:=fun i => Fin (n i)) (fun _ i => .count i.val) (fun _ _ _ h => Fin.ext (Word.count.inj h))

def pair (c : Codec K) (d : Codec L) : Codec (K.pair L) where
  enc i x := .node (c.enc i x.1) (d.enc i x.2)
  inj i _ _ h := Prod.ext (c.inj i _ _ (Word.node.inj h).1) (d.inj i _ _ (Word.node.inj h).2)
  iso f a := by
    constructor
    · intro h
      exact .pair ((c.iso f (fun i => (a i).1)).mp h.1) ((d.iso f (fun i => (a i).2)).mp h.2)
    · intro h
      exact ⟨(c.iso f (fun i => (a i).1)).mpr h.left,(d.iso f (fun i => (a i).2)).mpr h.right⟩

def through (c : Codec K) (p : ∀ i, B i → A i) (e : ∀ i (a b : B i), p i a=p i b → a=b) :
    Codec (K.field p) where
  enc i a := c.enc i (p i a)
  inj i a b h := e i a b (c.inj i _ _ h)
  iso f a := c.iso f (fun i => p (f i) (a i))

def sub (c : Codec K) (P : ∀ i, A i → Prop) : Codec (K.sub (P:=P)) :=
  c.through (fun _ => Subtype.val) (fun _ _ _ => Subtype.ext)

theorem eq (c : Codec K) {a b : ∀ i, A i} [dec : ∀ i, Decidable (a i=b i)]
    (ha : Ok K a) (hb : Ok K b) : WB X (fun i => decide (a i=b i)) := by
  have h := Read.two (a:=fun i => c.enc i (a i)) (b:=fun i => c.enc i (b i))
    Two.equal (c.put ha) (c.put hb)
  apply h.change
  intro i
  by_cases hz : a i=b i
  · simp [hz]
  have he : ¬c.enc i (a i)=c.enc i (b i) := fun e => hz (c.inj i _ _ e)
  simp [he,hz]

end Codec
end ConstrainedForest.PT
