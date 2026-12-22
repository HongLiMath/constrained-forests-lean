import PTTagged
import PTLogic
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
variable {X : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

theorem Ok.listCase {s : ∀ i, List (A i)} {b : ∀ i, B i} {c : ∀ i, A i → List (A i) → B i}
    (h : Ok K.seq s) (hb : Ok L b) (hc : Ok (K.arr (K.seq.arr L)) c) :
    Ok L (fun i => List.casesOn (motive:=fun _ => B i) (s i) (b i) (c i)) := by
  apply h.head.onOpt
  · intro Y f eq
    apply (hb.weaken f).congr
    intro i
    have e := eq i
    cases hu : s (f i) <;> simp_all
  intro Y f a ha eq
  have h1 : Ok (L.pre f) (fun i => c (f i) (a i) (s (f i)).tail) :=
    hc f a ha (Map.ident _) _ (h.tail.weaken f)
  apply h1.congr
  intro i
  have e := eq i
  cases hu : s (f i) with
  | nil => simp [hu] at e
  | cons z zs =>
    have hz : z=a i := by simpa [hu] using e
    rw [hz]
    rfl

theorem Ok.optCase {s : ∀ i, Option (A i)} {b : ∀ i, B i} {c : ∀ i, A i → B i}
    (h : Ok K.opt s) (hb : Ok L b) (hc : Ok (K.arr L) c) :
    Ok L (fun i => Option.casesOn (motive:=fun _ => B i) (s i) (b i) (c i)) := by
  apply (h.elimOpt hb hc).congr
  intro i
  cases s i <;> rfl

theorem Ok.sumCase {s : ∀ i, Sum (A i) (B i)} {a : ∀ i, A i → D i} {b : ∀ i, B i → D i}
    (h : Ok (K.sum L) s) (ha : Ok (K.arr U) a) (hb : Ok (L.arr U) b) :
    Ok U (fun i => Sum.casesOn (motive:=fun _ => D i) (s i) (a i) (b i)) := by
  apply h.onSum
  · intro Y f x hx eq
    have h1 : Ok (U.pre f) (fun i => a (f i) (x i)) := ha f x hx
    exact h1.congr fun i => by rw [eq]
  intro Y f x hx eq
  have h1 : Ok (U.pre f) (fun i => b (f i) (x i)) := hb f x hx
  exact h1.congr fun i => by rw [eq]

theorem Ok.prodCase {s : ∀ i, A i × B i} {c : ∀ i, A i → B i → D i}
    (h : Ok (K.pair L) s) (hc : Ok (K.arr (L.arr U)) c) :
    Ok U (fun i => Prod.casesOn (motive:=fun _ => D i) (s i) (c i)) := by
  have h1 : Ok U (fun i => c i (s i).1 (s i).2) :=
    hc (Map.ident _) _ h.1 (Map.ident _) _ h.2
  exact h1.congr fun i => by cases s i; rfl

theorem Ok.swap {s : ∀ i, A i × B i} (h : Ok (K.pair L) s) :
    Ok (L.pair K) (fun i => (s i).swap) := Ok.mk h.snd h.fst

theorem Ok.imp {p q : X.dom → Prop} [dp : ∀ i, Decidable (p i)] [dq : ∀ i, Decidable (q i)]
    (hp : WB X (fun i => decide (p i))) (hq : WB X (fun i => decide (q i))) :
    WB X (fun i => decide (p i → q i)) :=
  decide_iff (b:=fun i => !decide (p i) || decide (q i))
    (.two (a:=fun i => !decide (p i)) (b:=fun i => decide (q i)) Two.or
      (.one (a:=fun i => decide (p i)) One.not hp) hq) (by intro i; by_cases hh : p i <;> simp [hh])
end ConstrainedForest.PT
