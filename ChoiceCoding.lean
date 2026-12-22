import OptionAccess
/-! Storage of optional and tagged records. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

def kWord (X : Scope) : Kind X (fun _ => Word) := .data (fun _ => id)
def payload {α : Type} (e : α → Word) (v : Option α) := (v.map e).getD .nil

def Codec.opt (c : Codec K) : Codec K.opt where
  enc i := packOpt (c.enc i)
  inj i a b h := by
    cases a <;> cases b <;> simp [packOpt,tag] at h ⊢
    exact c.inj i _ _ h
  iso {Y} f a := by
    constructor
    · intro h
      change Ok (kWord Y) (fun i => packOpt (c.enc (f i)) (a i))
      apply Ok.onOpt (K:=K.pre f) h
      · intro Z g h0
        have ha : Ok (kWord Z) (fun _ => tag false .nil) := Read.const _
        exact ha.congr fun i => by rw [h0]; rfl
      intro Z g b hb he
      have hx : Ok (kWord Z) (fun i => tag true (c.enc (f (g i)) (b i))) :=
        Read.pair (Read.const _) ((c.pre (f ∘ₚ g)).put hb)
      exact hx.congr fun i => by rw [he]; rfl
    intro h
    have hh : Read Y (fun i => Word.node (.flag (a i).isSome) (payload (c.enc (f i)) (a i))) :=
      h.change fun i => by cases a i <;> rfl
    refine ⟨hh.left,?_⟩
    intro Z g b he
    apply ((c.pre (f ∘ₚ g)).unpack (x:=b))
    exact (hh.right.pull g).change (fun i => by rw [he]; rfl)

def Codec.sum (c : Codec K) (d : Codec L) : Codec (K.sum L) :=
  (c.opt.pair d.opt).through (B:=fun i => Sum (A i) (B i))
    (fun _ z => (inLeft z,inRight z)) (by
      intro i a b h
      cases a <;> cases b <;> simp_all [inLeft,inRight])

namespace Ok
theorem inl {a : ∀ i, A i} (L : Kind X B) (h : Ok K a) :
    Ok (K.sum L) (fun i => Sum.inl (a i)) := ⟨h.some,none _⟩
theorem inr {b : ∀ i, B i} (K : Kind X A) (h : Ok L b) :
    Ok (K.sum L) (fun i => Sum.inr (b i)) := ⟨none _,h.some⟩

theorem onSum {s : ∀ i, Sum (A i) (B i)} (h : Ok (K.sum L) s) {z : ∀ i, D i}
    (hl : ∀ {Y} (f : Y ⟶ₚ X) (a : ∀ i, A (f i)), Ok (K.pre f) a →
      (∀ i, s (f i)=Sum.inl (a i)) → Ok (U.pre f) (fun i => z (f i)))
    (hr : ∀ {Y} (f : Y ⟶ₚ X) (b : ∀ i, B (f i)), Ok (L.pre f) b →
      (∀ i, s (f i)=Sum.inr (b i)) → Ok (U.pre f) (fun i => z (f i))) : Ok U z := by
  apply onOpt (K:=K) (o:=fun i => inLeft (s i)) h.1
  · intro Y f he
    have hy : ∀ i, (inRight (s (f i))).isSome=true := by
      intro i
      have hi := he i
      cases hh : s (f i) <;> simp_all [inLeft,inRight]
    let b := fun i => (inRight (s (f i))).get (hy i)
    have hb : ∀ i, inRight (s (f i))=Option.some (b i) := fun i => (Option.some_get (hy i)).symm
    apply hr f b (h.2.2 f b hb)
    intro i
    have hi := hb i
    cases hh : s (f i) <;> simp_all [inRight]
  · intro Y f a ha he
    apply hl f a ha
    intro i
    have hi := he i
    cases hh : s (f i) <;> simp_all [inLeft]
end Ok
end ConstrainedForest.PT
