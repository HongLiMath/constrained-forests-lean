import PolySelect
/-! Rules for the primitive decisions and scalar operations, including comparisons via an injective encoding. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

theorem Ok.rel {a b : ∀ i, A i} (c : Codec K) {p : X.dom → Bool} (ha : Ok K a) (hb : Ok K b)
    (h : ∀ i, p i=true ↔ a i=b i) : WB X p := by
  classical
  apply (c.eq ha hb).change
  intro i
  exact congrArg Word.flag (Bool.eq_iff_iff.mpr (by simp [h i]))

theorem Ok.beq {a b : ∀ i, A i} [q : ∀ i, BEq (A i)] [hq : ∀ i, LawfulBEq (A i)]
    (c : Codec K) (ha : Ok K a) (hb : Ok K b) : WB X (fun i => a i == b i) :=
  rel c ha hb fun _ => beq_iff_eq

theorem Ok.decide_iff {p : X.dom → Prop} [d : ∀ i, Decidable (p i)]
    {b : X.dom → Bool} (hb : WB X b) (h : ∀ i, b i=true ↔ p i) :
    WB X (fun i => decide (p i)) := by
  apply hb.change
  intro i
  exact congrArg Word.flag (Bool.eq_iff_iff.mpr (by simp [h i]))

theorem Ok.mem {xs : ∀ i, List (A i)} {a : ∀ i, A i} [d : ∀ i, Decidable (a i ∈ xs i)]
    (c : Codec K) (ha : Ok K a) (h : Ok K.seq xs) : WB X (fun i => decide (a i ∈ xs i)) := by
  classical
  let p := fun i (b : A i) => decide (a i=b)
  have hp : Ok (K.arr (kBool X)) p := by
    apply Ok.lam
    intro Y f x hx
    exact (c.pre f).eq (ha.weaken f) hx
  apply decide_iff (b:=fun i => (xs i).any (p i)) (Ok.any (p:=p) h @hp)
  intro i
  simp [p,List.any_eq_true]

theorem Ok.nonempty {a : ∀ i, Option (A i)} (h : Ok K.opt a) :
    WB X (fun i => (a i).isNone) := by
  apply (Read.one (a:=fun i => (a i).isSome) One.not h.1).change
  intro i
  dsimp
  cases a i <;> rfl

theorem Ok.mapOpt {o : ∀ i, Option (A i)} {u : ∀ i, A i → B i} (h : Ok K.opt o)
    (hu : Ok (K.arr L) u) : Ok L.opt (fun i => (o i).map (u i)) := by
  apply Ok.onOpt h
  · intro Y f he
    exact (Ok.none (L.pre f)).congr fun i => by rw [he]; rfl
  intro Y f a ha he
  have hx : Ok (L.pre f) (fun i => u (f i) (a i)) := hu f a ha
  exact hx.some.congr fun i => by rw [he]; rfl

theorem Ok.elimOpt {o : ∀ i, Option (A i)} {b : ∀ i, B i} {u : ∀ i, A i → B i} (h : Ok K.opt o)
    (hb : Ok L b) (hu : Ok (K.arr L) u) : Ok L (fun i => (o i).elim (b i) (u i)) := by
  apply Ok.onOpt h
  · intro Y f he
    exact (hb.weaken f).congr fun i => by rw [he]; rfl
  intro Y f a ha he
  have hx : Ok (L.pre f) (fun i => u (f i) (a i)) := hu f a ha
  exact hx.congr fun i => by rw [he]; rfl

theorem Ok.filterMap {xs : ∀ i, List (A i)} {u : ∀ i, A i → Option (B i)} (h : Ok K.seq xs)
    (hu : Ok (K.arr L.opt) u) : Ok L.seq (fun i => (xs i).filterMap (u i)) := by
  let v := fun i x => (u i x).toList
  have hv : Ok (K.arr L.seq) v := by
    apply Ok.lam
    intro Y f a ha
    apply Ok.onOpt (K:=L.pre f) (o:=fun i => u (f i) (a i)) (hu f a ha)
    · intro Z g he
      exact (Ok.nil ((L.pre f).pre g)).congr fun i => by unfold v; rw [he]; rfl
    intro Z g b hb he
    exact (hb.cons (Ok.nil _)).congr fun i => by unfold v; rw [he]; rfl
  apply (Ok.flatMap (p:=v) h @hv).congr
  intro i
  generalize xs i = z
  induction z with
  | nil => rfl
  | cons a z ih =>
    rw [List.flatMap_cons,List.filterMap_cons,ih]
    unfold v
    cases u i a <;> rfl

theorem Ok.sumRat {xs : X.dom → List Rat} (h : Ok (kRat X).seq xs) : WQ X (fun i => (xs i).sum) :=
  .one (a:=xs) One.units ((Codec.rat X).seq.put h)
end ConstrainedForest.PT
