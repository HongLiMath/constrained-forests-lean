import PolyKinds
/-! Observers for sums and primitive types, plus the abstraction, application and change-of-input rules. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B}

def kNat (X : Scope) : Kind X (fun _ => Nat) := .data (fun _ => .count)
def kBool (X : Scope) : Kind X (fun _ => Bool) := .data (fun _ => .flag)
def kInt (X : Scope) : Kind X (fun _ => Int) := .data (fun _ => .integer)
def kRat (X : Scope) : Kind X (fun _ => Rat) := .data (fun _ => .frac)
def kFin (X : Scope) (n : X.dom → Nat) : Kind X (fun i => Fin (n i)) :=
  .data (fun _ j => .count j.val)
def kUnit (X : Scope) : Kind X (fun _ => Unit) := .triv X _

def Kind.opt (K : Kind X A) : Kind X (fun i => Option (A i)) where
  atMap {Y} f o := WB Y (fun i => (o i).isSome) ∧ ∀ {Z : Scope} (g : Z ⟶ₚ Y)
    (a : ∀ i, A (f (g i))), (∀ i, o (g i)=some (a i)) → K.atMap (f ∘ₚ g) a
  pull _ g _ h := ⟨h.1.pull g,fun r a ha => h.2 (g ∘ₚ r) a ha⟩
  vac f _ h := ⟨.empty h _,fun r _ _ => K.vac (f ∘ₚ r) _ (fun i => h (r i))⟩
  glue {Y} f _ b hb h := by
    refine ⟨Read.test hb (h true).1 (h false).1,?_⟩
    intro Z g a ha
    apply K.glue (f ∘ₚ g) _ (fun i => b (g i)) (hb.pull g)
    intro t
    let e := cond (X:=Z) (fun i => b (g i)) t
    let r := (g ∘ₚ e).into (p:=fun i => b i=t) (fun i => i.property)
    exact (h t).2 r _ (fun i => ha i.val)

def inLeft {α β : Type} : Sum α β → Option α
  | .inl a => some a
  | .inr _ => none
def inRight {α β : Type} : Sum α β → Option β
  | .inl _ => none
  | .inr b => some b

def Kind.sum (K : Kind X A) (L : Kind X B) : Kind X (fun i => Sum (A i) (B i)) :=
  Kind.meet (K.opt.field fun _ => inLeft) (L.opt.field fun _ => inRight)

def Kind.sub {P : ∀ i, A i → Prop} (K : Kind X A) : Kind X (fun i => {x // P i x}) :=
  K.field (fun _ => Subtype.val)

variable {a : ∀ i, A i} {b : ∀ i, B i}
theorem Ok.weaken (h : Ok K a) (f : Y ⟶ₚ X) : Ok (K.pre f) (fun i => a (f i)) :=
  K.pull (Map.ident X) f a h
theorem Ok.vac (K : Kind X A) (a : ∀ i, A i) (h : ∀ _i : X.dom, False) : Ok K a :=
  K.vac (Map.ident X) a h
theorem Ok.congr {a' : ∀ i, A i} (h : Ok K a) (e : ∀ i, a i=a' i) : Ok K a' := (funext e) ▸ h
theorem Ok.cases {p : X.dom → Bool} (h : WB X p)
    (h' : ∀ t, Ok (K.pre (cond (X:=X) p t)) (fun i => a i.val)) : Ok K a :=
  K.glue (Map.ident X) a p h h'
theorem Ok.cover {p : X.dom → Bool} (h : WB X p)
    (hl : ∀ {Y} (g : Y ⟶ₚ X), (∀ i, p (g i)=true) → Ok (K.pre g) (fun i => a (g i)))
    (hr : ∀ {Y} (g : Y ⟶ₚ X), (∀ i, p (g i)=false) → Ok (K.pre g) (fun i => a (g i))) :
    Ok K a := by
  apply Ok.cases h
  intro t
  cases t
  · exact hr _ (fun i => i.property)
  · exact hl _ (fun i => i.property)

theorem Ok.app {v : ∀ i, A i → B i} (hv : Ok (K.arr L) v) (ha : Ok K a) :
    Ok L (fun i => v i (a i)) := hv (Map.ident _) a ha

theorem Ok.lam {v : ∀ i, A i → B i}
    (h : ∀ {Y : Scope} (f : Y ⟶ₚ X) (x : ∀ i, A (f i)),
      Ok (K.pre f) x → Ok (L.pre f) (fun i => v (f i) (x i))) : Ok (K.arr L) v :=
  fun f x e => h f x e

theorem Ok.mk (ha : Ok K a) (hb : Ok L b) : Ok (K.pair L) (fun i => (a i,b i)) :=
  ⟨ha,hb⟩
theorem Ok.fst {p : ∀ i, A i × B i} (h : Ok (K.pair L) p) : Ok K (fun i => (p i).1) := h.1
theorem Ok.snd {p : ∀ i, A i × B i} (h : Ok (K.pair L) p) : Ok L (fun i => (p i).2) := h.2

theorem Ok.get {s : ∀ i, List (A i)} {j : X.dom → Nat}
    (h : Ok K.seq s) (hj : WI X j) (hle : ∀ i, j i < (s i).length) :
    Ok K (fun i => (s i)[j i]'(hle i)) := h.2 (Map.ident _) j hj hle

theorem Ok.length {s : ∀ i, List (A i)} (h : Ok K.seq s) :
    WI X (fun i => (s i).length) := h.1

theorem Ok.seq {s : ∀ i, List (A i)} (hl : WI X (fun i => (s i).length))
    (h : ∀ {Y : Scope} (f : Y ⟶ₚ X) (j : Y.dom → Nat), WI Y j →
      ∀ h : ∀ i, j i < (s (f i)).length,
        Ok (K.pre f) (fun i => (s (f i))[j i]'(h i))) : Ok K.seq s := ⟨hl, fun f j hj he => h f j hj he⟩
end ConstrainedForest.PT
