import TapeLanguage
/-! Finite composition, table construction, and bounded iteration over a single input and a value oracle. The data of a loop state may depend on the input. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
/-- A derivation is an algorithm on the entire family of inputs. The same deterministic program works for all indices in the scope. -/
inductive Read : (X : Scope) → (X.dom → Word) → Prop where
  | input (X : Scope) : Read X X.input
  | const {X : Scope} (w : Word) : Read X (fun _ => w)
  | sub {X Y : Scope} {z : X.dom → Word} (r : Y.dom → X.dom)
      (oracle : ∀ i, X.oracle (r i)=Y.oracle i)
      (given : Read Y (fun i => X.input (r i))) (prog : Read X z) :
      Read Y (fun i => z (r i))
  | left {X : Scope} {a b : X.dom → Word} (h : Read X (fun i => .node (a i) (b i))) : Read X a
  | right {X : Scope} {a b : X.dom → Word} (h : Read X (fun i => .node (a i) (b i))) : Read X b
  | pair {X : Scope} {a b : X.dom → Word} (p : Read X a) (q : Read X b) :
      Read X (fun i => .node (a i) (b i))
  | one {X : Scope} {A B : Type} {c : A → Word} {d : B → Word} {f : A → B}
      {a : X.dom → A} (op : One c d f) (p : Read X (fun i => c (a i))) :
      Read X (fun i => d (f (a i)))
  | two {X : Scope} {A B C : Type} {c : A → Word} {d : B → Word} {e : C → Word}
      {f : A → B → C} {a : X.dom → A} {b : X.dom → B}
      (op : Two c d e f) (p : Read X (fun i => c (a i))) (q : Read X (fun i => d (b i))) :
      Read X (fun i => e (f (a i) (b i)))
  | query {X : Scope} {s : X.dom → List Bool} (h : Read X (fun i => arr .flag (s i))) :
      Read X (fun i => .flag (X.oracle i (s i)))
  | test {X : Scope} {p : X.dom → Bool} {z : X.dom → Word}
      (q : Read X (fun i => .flag (p i)))
      (yes : Read (X.restrict (fun i => p i=true)) (fun i => z i.val))
      (no : Read (X.restrict (fun i => p i=false)) (fun i => z i.val)) : Read X z
  | tab {X : Scope} {k : X.dom → Nat} {v : ∀ i, Fin (k i) → Word}
      (len : Read X (fun i => .count (k i)))
      (body : Read (X.columns k) (fun i => v i.1 i.2)) :
      Read X (fun i => pack (List.ofFn (v i)))
  | loop {X : Scope} {k b : X.dom → Nat} (s : X.dom → Nat → Word)
      (steps : Read X (fun i => .count (k i))) (budget : Read X (fun i => .count (b i)))
      (space : ∀ i j, j ≤ k i → (s i j).size ≤ b i)
      (start : Read X (fun i => s i 0))
      (more : Read (X.history k s) (fun i => s i.1 (i.2.val+1))) :
      Read X (fun i => s i (k i))

variable {X Y Z : Scope}

structure Map (Y X : Scope) where
  go : Y.dom → X.dom
  same : ∀ i, X.oracle (go i) = Y.oracle i
  access : Read Y (fun i => X.input (go i))

infixr:25 " ⟶ₚ " => Map
instance : CoeFun (Y ⟶ₚ X) (fun _ => Y.dom → X.dom) := ⟨Map.go⟩
def Map.ident (X : Scope) : X ⟶ₚ X := ⟨id,fun _ => rfl,.input X⟩
def Map.comp (f : Y ⟶ₚ X) (g : Z ⟶ₚ Y) : Z ⟶ₚ X :=
  ⟨fun i => f (g i),fun i => (f.same (g i)).trans (g.same i),
    .sub g.go g.same g.access f.access⟩
infixr:80 " ∘ₚ " => Map.comp

theorem Read.pull {a : X.dom → Word} (h : Read X a) (f : Y ⟶ₚ X) : Read Y (fun i => a (f i)) :=
  Read.sub f.go f.same f.access h

theorem Read.change {a b : X.dom → Word} (h : Read X a) (e : ∀ i, a i=b i) : Read X b :=
  (funext e) ▸ h

def only (p : X.dom → Prop) : X.restrict p ⟶ₚ X := ⟨Subtype.val,fun _ => rfl,.input _⟩
def Map.into (f : Y ⟶ₚ X) {p : X.dom → Prop} (h : ∀ i, p (f i)) : Y ⟶ₚ X.restrict p :=
  ⟨fun i => ⟨f i,h i⟩,f.same,f.access⟩

def Map.forget {A : X.dom → Type} (f : ∀ i, A i → Word) : X.extend f ⟶ₚ X :=
  ⟨Sigma.fst,fun _ => rfl,.left (b:=fun i => f i.1 i.2) (.input _)⟩
theorem Read.extra {A : X.dom → Type} (f : ∀ i, A i → Word) :
    Read (X.extend f) (fun i => f i.1 i.2) :=
  .right (a:=fun i : (i : X.dom) × A i => X.input i.1) (.input _)

theorem Read.empty (h : ∀ _i : X.dom, False) (f : X.dom → Word) : Read X f :=
  (Read.const .nil).change fun i => (h i).elim
end ConstrainedForest.PT
