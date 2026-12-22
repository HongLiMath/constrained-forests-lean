import Readable
/-! Uniform access to structured values. A function can be applied under any polynomial change of input, including a fresh loop index. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type}
abbrev WI (X : Scope) (k : X.dom → Nat) := Read X (fun i => .count (k i))
abbrev WB (X : Scope) (p : X.dom → Bool) := Read X (fun i => .flag (p i))
abbrev WQ (X : Scope) (p : X.dom → Rat) := Read X (fun i => .frac (p i))
abbrev WZ (X : Scope) (p : X.dom → Int) := Read X (fun i => .integer (p i))
abbrev cond (b : X.dom → Bool) (t : Bool) := only (X:=X) (fun i => b i=t)

structure Kind (X : Scope) (A : X.dom → Type) where
  atMap : ∀ {Y : Scope} (f : Y ⟶ₚ X), (∀ i, A (f i)) → Prop
  pull : ∀ {Y Z : Scope} (f : Y ⟶ₚ X) (g : Z ⟶ₚ Y) (a : ∀ i, A (f i)),
    atMap f a → atMap (f ∘ₚ g) (fun i => a (g i))
  vac : ∀ {Y : Scope} (f : Y ⟶ₚ X) (a : ∀ i, A (f i)), (∀ _i : Y.dom, False) → atMap f a
  glue : ∀ {Y : Scope} (f : Y ⟶ₚ X) (a : ∀ i, A (f i)) (b : Y.dom → Bool), WB Y b →
    (∀ t, atMap (f ∘ₚ cond (X:=Y) b t) (fun i => a i.val)) → atMap f a

def Ok (K : Kind X A) (a : ∀ i, A i) := K.atMap (Map.ident X) a

namespace Kind
def pre (K : Kind X A) (f : Y ⟶ₚ X) : Kind Y (fun i => A (f i)) where
  atMap g := K.atMap (f ∘ₚ g)
  pull _ h _ := K.pull _ h _
  vac _ _ := K.vac _ _
  glue g a b := K.glue (f ∘ₚ g) a b

def data (c : ∀ i, A i → Word) : Kind X A where
  atMap {Y} f a := Read Y (fun i => c (f i) (a i))
  pull _ g _ h := h.pull g
  vac _ _ h := Read.empty h _
  glue _ _ _ h h' := .test h (h' true) (h' false)

def triv (X : Scope) (A : X.dom → Type) : Kind X A where
  atMap _ _ := True
  pull _ _ _ _ := True.intro
  vac _ _ _ := True.intro
  glue _ _ _ _ _ := True.intro

def meet (K L : Kind X A) : Kind X A where
  atMap f a := K.atMap f a ∧ L.atMap f a
  pull f g a h := ⟨K.pull f g a h.1,L.pull f g a h.2⟩
  vac f a h := ⟨K.vac f a h,L.vac f a h⟩
  glue f a b h h' := ⟨K.glue f a b h (fun t => (h' t).1),L.glue f a b h (fun t => (h' t).2)⟩

def field (K : Kind X A) (p : ∀ i, B i → A i) : Kind X B where
  atMap f a := K.atMap f (fun i => p (f i) (a i))
  pull f g _ := K.pull f g _
  vac f _ := K.vac f _
  glue f a b := K.glue f (fun i => p (f i) (a i)) b

def arr (K : Kind X A) (L : Kind X B) : Kind X (fun i => A i → B i) where
  atMap {Y} f h := ∀ {Z : Scope} (g : Z ⟶ₚ Y) (a : ∀ i, A (f (g i))),
    K.atMap (f ∘ₚ g) a → L.atMap (f ∘ₚ g) (fun i => h (g i) (a i))
  pull _ g _ hh _ r a ha := hh (g ∘ₚ r) a ha
  vac _ _ he _ r _ _ := L.vac _ _ (fun i => he (r i))
  glue {Y} f _ b hb hh := by
    intro Z g a ha
    apply L.glue (f ∘ₚ g) _ (fun i => b (g i)) (hb.pull g)
    intro t
    let e := cond (X:=Z) (fun i => b (g i)) t
    let r := (g ∘ₚ e).into (p:=fun i => b i=t) (fun i => i.property)
    exact hh t r _ (K.pull (f ∘ₚ g) e a ha)

def pair (K : Kind X A) (L : Kind X B) : Kind X (fun i => A i × B i) :=
  meet (K.field fun _ z => z.1) (L.field fun _ z => z.2)

def seq (K : Kind X A) : Kind X (fun i => List (A i)) where
  atMap {Y} f xs := WI Y (fun i => (xs i).length) ∧
    ∀ {Z : Scope} (g : Z ⟶ₚ Y) (j : Z.dom → Nat), WI Z j →
      ∀ h : ∀ i, j i < (xs (g i)).length,
        K.atMap (f ∘ₚ g) (fun i => (xs (g i))[j i]'(h i))
  pull _ g _ h := ⟨h.1.pull g,fun r j hj he => h.2 (g ∘ₚ r) j hj he⟩
  vac f _ h := ⟨Read.empty h _,fun r _ _ _ => K.vac (f ∘ₚ r) _ (fun i => h (r i))⟩
  glue {Y} f _ b hb h := by
    refine ⟨Read.test hb (h true).1 (h false).1,?_⟩
    intro Z g j hj he
    apply K.glue (f ∘ₚ g) _ (fun i => b (g i)) (hb.pull g)
    intro t
    let e := cond (X:=Z) (fun i => b (g i)) t
    let r := (g ∘ₚ e).into (p:=fun i => b i=t) (fun i => i.property)
    exact (h t).2 r _ (hj.pull e) (fun i => he i.val)

end Kind
end ConstrainedForest.PT
