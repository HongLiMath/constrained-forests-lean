import TableCoding
/-! Case distinction on booleans and optional data, with no need to compute the unused branch. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

namespace Ok
variable {o : ∀ i, Option (A i)} {z : ∀ i, B i}

theorem none (K : Kind X A) : Ok K.opt (fun _ => Option.none) := by
  refine ⟨Read.const (.flag false),?_⟩
  intro Y f a h
  exact K.vac _ a fun i => Option.noConfusion (h i)
theorem some {a : ∀ i, A i} (h : Ok K a) : Ok K.opt (fun i => Option.some (a i)) := by
  refine ⟨Read.const (.flag true),?_⟩
  intro Y f b hb
  have he : (fun i => a (f i))=b := funext fun i => Option.some.inj (hb i)
  rw [←he]
  exact h.weaken f

theorem onOpt (h : Ok K.opt o)
    (hn : ∀ {Y} (f : Y ⟶ₚ X), (∀ i, o (f i)=Option.none) → Ok (L.pre f) (fun i => z (f i)))
    (hs : ∀ {Y} (f : Y ⟶ₚ X) (a : ∀ i, A (f i)), Ok (K.pre f) a →
      (∀ i, o (f i)=Option.some (a i)) → Ok (L.pre f) (fun i => z (f i))) : Ok L z := by
  apply Ok.cover (p:=fun i => (o i).isSome) h.1
  · intro Y f he
    let a := fun i => (o (f i)).get (he i)
    have ha : ∀ i, o (f i)=Option.some (a i) := fun i => (Option.some_get (he i)).symm
    exact hs f a (h.2 f a ha) ha
  intro Y f he
  apply hn f
  intro i
  have := he i
  cases hx : o (f i) <;> simp_all

theorem ite {P : X.dom → Prop} [d : ∀ i, Decidable (P i)]
    (hp : WB X (fun i => decide (P i))) {a b : ∀ i, A i} (ha : Ok K a) (hb : Ok K b) :
    Ok K (fun i => if P i then a i else b i) := by
  apply Ok.cover hp
  · intro Y f h
    exact (ha.weaken f).congr fun i => (if_pos (of_decide_eq_true (h i))).symm
  · intro Y f h
    exact (hb.weaken f).congr fun i => (if_neg (of_decide_eq_false (h i))).symm

theorem dite {P : X.dom → Prop} [d : ∀ i, Decidable (P i)]
    (hp : WB X (fun i => decide (P i))) {a : ∀ i, P i → A i} {b : ∀ i, ¬P i → A i}
    (ha : ∀ {Y} (f : Y ⟶ₚ X) (h : ∀ i, P (f i)), Ok (K.pre f) (fun i => a (f i) (h i)))
    (hb : ∀ {Y} (f : Y ⟶ₚ X) (h : ∀ i, ¬P (f i)), Ok (K.pre f) (fun i => b (f i) (h i))) :
    Ok K (fun i => if h : P i then a i h else b i h) := by
  apply Ok.cover hp
  · intro Y f h
    have hu := fun i => of_decide_eq_true (h i)
    exact (ha f hu).congr fun i => (dif_pos (hu i)).symm
  · intro Y f h
    have hu := fun i => of_decide_eq_false (h i)
    exact (hb f hu).congr fun i => (dif_neg (hu i)).symm
end Ok
end ConstrainedForest.PT
