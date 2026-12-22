import PolyFlatten
/-! Filtering and finding witnesses without any assumption on the number of successful tests. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

namespace Ok
variable {xs : ∀ i, List (A i)} {p : ∀ i, A i → Bool}

theorem guard {b : X.dom → Bool} (hb : WB X b) {a c : ∀ i, A i} (ha : Ok K a) (hc : Ok K c) :
    Ok K (fun i => if b i then a i else c i) := by
  apply Ok.cover hb
  · intro Y f h
    exact (ha.weaken f).congr fun i => (if_pos (h i)).symm
  · intro Y f h
    exact (hc.weaken f).congr fun i => (if_neg (Bool.not_eq_true _ |>.mpr (h i))).symm

theorem filter (h : Ok K.seq xs) (hp : Ok (K.arr (kBool X)) p) :
    Ok K.seq (fun i => (xs i).filter (p i)) := by
  let v := fun i x => if p i x then [x] else []
  have hv : Ok (K.arr K.seq) v := by
    apply Ok.lam
    intro Y f a ha
    have hb : WB Y (fun i => p (f i) (a i)) := hp f a ha
    exact guard (K:=(K.pre f).seq) hb (cons ha (nil _)) (nil (K.pre f))
  apply (flatMap (p:=v) h @hv).congr
  intro i
  generalize xs i = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,ih,List.filter_cons]
    cases hq : p i a <;> simp [v,hq]

theorem head {xs : ∀ i, List (A i)} (h : Ok K.seq xs) :
    Ok K.opt (fun i => (xs i).head?) := by
  apply Ok.cover (p:=fun i => (xs i).isEmpty) h.isEmpty
  · intro Y f he
    apply (none (K.pre f)).congr
    intro i
    have hi := he i
    cases hx : xs (f i) <;> simp_all
  · intro Y f he
    have hl : ∀ i, 0 < (xs (f i)).length := by
      intro i
      have hi := he i
      cases hx : xs (f i) <;> simp_all
    have ha : Ok (K.pre f) (fun i => (xs (f i))[0]'(hl i)) :=
      h.2 f _ (Read.const (.count 0)) hl
    exact ha.some.congr fun i => by simp [List.head?_eq_getElem?,List.getElem?_eq_getElem (hl i)]

theorem find (h : Ok K.seq xs) (hp : Ok (K.arr (kBool X)) p) :
    Ok K.opt (fun i => (xs i).find? (p i)) :=
  (head (filter (p:=p) h @hp)).congr (fun _ => by simp)

theorem any (h : Ok K.seq xs) (hp : Ok (K.arr (kBool X)) p) :
    Ok (kBool X) (fun i => (xs i).any (p i)) := by
  have hs := find (p:=p) h @hp
  have hh : WB X (fun i => ((xs i).find? (p i)).isSome) := hs.1
  apply hh.change
  intro i
  apply congrArg Word.flag
  dsimp only
  generalize xs i = l
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p i a <;> simp [hp,ih]

theorem all (h : Ok K.seq xs) (hp : Ok (K.arr (kBool X)) p) :
    Ok (kBool X) (fun i => (xs i).all (p i)) := by
  let q := fun i x => !(p i x)
  have hq : Ok (K.arr (kBool X)) q := by
    apply Ok.lam
    intro Y f a ha
    exact Read.one (a:=fun i => p (f i) (a i)) One.not (hp f a ha)
  have hh := Read.one (a:=fun i => (xs i).any (q i)) One.not (any (p:=q) h @hq)
  apply hh.change
  intro i
  apply congrArg Word.flag
  dsimp only [q]
  generalize xs i = l
  induction l with
  | nil => rfl
  | cons a l ih => cases hp : p i a <;> simp only [List.any_cons,List.all_cons,hp] <;> simp_all

theorem isSome {o : ∀ i, Option (A i)} (h : Ok K.opt o) :
    Ok (kBool X) (fun i => (o i).isSome) := h.1

theorem getD {o : ∀ i, Option (A i)} {z : ∀ i, A i} (h : Ok K.opt o) (hz : Ok K z) :
    Ok K (fun i => (o i).getD (z i)) := by
  apply onOpt h
  · intro Y f he
    exact (hz.weaken f).congr fun i => by rw [he]; rfl
  intro Y f a ha he
  exact ha.congr fun i => by rw [he]; rfl

theorem headD {z : ∀ i, A i} (h : Ok K.seq xs) (hz : Ok K z) :
    Ok K (fun i => (xs i).headD (z i)) :=
  (h.head.getD hz).congr fun i => by cases xs i <;> rfl
end Ok
end ConstrainedForest.PT
