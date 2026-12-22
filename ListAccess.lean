import ChoiceCoding
/-! Tabulation, mapping, and concatenation for lists of arbitrary computational types, including lists of functions. -/
set_option autoImplicit false
namespace ConstrainedForest.PT
variable {X Y Z : Scope} {A B D : X.dom → Type} {K : Kind X A} {L : Kind X B} {U : Kind X D}

namespace Ok
variable {xs ys : ∀ i, List (A i)} {a : ∀ i, A i}

theorem nil (K : Kind X A) : Ok K.seq (fun _ => []) := by
  apply Ok.seq (Read.const (.count 0))
  intro Y f j _ he
  exact Ok.vac _ _ fun i => Nat.not_lt_zero _ (he i)

theorem cons (ha : Ok K a) (h : Ok K.seq xs) : Ok K.seq (fun i => a i :: xs i) := by
  apply Ok.seq (Read.one (a:=fun i => (xs i).length) One.succ h.length)
  intro Y f j hj he
  have ht := Read.two (a:=j) (b:=fun _ => 1) Two.nlt hj (.const _)
  apply Ok.cover ht
  · intro Z g hg
    apply ((ha.weaken f).weaken g).congr
    intro i
    have hi : j (g i)=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (of_decide_eq_true (hg i)))
    simp [hi]
  · intro Z g hg
    have hu : ∀ i, ¬ j (g i)<1 := fun i => of_decide_eq_false (hg i)
    let k := fun i => j (g i) - 1
    have hk : WI Z k := Read.two (a:=fun i => j (g i)) (b:=fun _ => 1) Two.nsub (hj.pull g) (.const _)
    have hl : ∀ i, k i < (xs (f (g i))).length := by
      intro i
      have := he (g i)
      simp only [List.length_cons] at this
      have := hu i
      unfold k
      omega
    have hp : Ok ((K.pre f).pre g) (fun i => (xs (f (g i)))[k i]'(hl i)) :=
      h.2 (f ∘ₚ g) k hk hl
    apply hp.congr
    intro i
    have : j (g i)=k i+1 := by have := hu i; unfold k; omega
    simp [this]

theorem map {p : ∀ i, A i → B i} (h : Ok K.seq xs) (hh : Ok (K.arr L) p) :
    Ok L.seq (fun i => (xs i).map (p i)) := by
  apply Ok.seq
  · simpa using h.length
  intro Y f j hj he
  have hl : ∀ i, j i < (xs (f i)).length := by simpa using he
  have ha : Ok (K.pre f) (fun i => (xs (f i))[j i]'(hl i)) := h.2 f j hj hl
  have hb : Ok (L.pre f) (fun i => p (f i) ((xs (f i))[j i]'(hl i))) := hh f _ ha
  exact hb.congr (fun i => by simp)

theorem mapOf {p : ∀ i, A i → B i} (h : Ok K.seq xs)
    (hf : ∀ {Y : Scope} (f : Y ⟶ₚ X) (a : ∀ i, A (f i)),
      Ok (K.pre f) a → (∀ i, a i ∈ xs (f i)) → Ok (L.pre f) (fun i => p (f i) (a i))) :
    Ok L.seq (fun i => (xs i).map (p i)) := by
  apply Ok.seq
  · simpa using h.length
  intro Y f j hj he
  have hl : ∀ i, j i < (xs (f i)).length := by simpa using he
  exact (hf f (fun i => (xs (f i))[j i]'(hl i)) (h.2 f j hj hl)
    (fun _ => List.getElem_mem _)).congr fun _ => by simp

theorem append (hx : Ok K.seq xs) (hy : Ok K.seq ys) :
    Ok K.seq (fun i => xs i ++ ys i) := by
  apply Ok.seq
  · simp only [List.length_append]
    exact Read.two (a:=fun i => (xs i).length) (b:=fun i => (ys i).length) Two.nadd hx.length hy.length
  intro Y f j hj he
  let m := fun i => (xs (f i)).length
  have hm : WI Y m := hx.length.pull f
  apply Ok.cover (Read.two (a:=j) (b:=m) Two.nlt hj hm)
  · intro Z g hg
    have hl : ∀ i, j (g i) < (xs (f (g i))).length := fun i => of_decide_eq_true (hg i)
    have hp : Ok ((K.pre f).pre g) (fun i => (xs (f (g i)))[j (g i)]'(hl i)) :=
      hx.2 (f ∘ₚ g) _ (hj.pull g) hl
    exact hp.congr fun i => (List.getElem_append_left (hl i)).symm
  · intro Z g hg
    have hu : ∀ i, m (g i) ≤ j (g i) := fun i => Nat.le_of_not_lt (of_decide_eq_false (hg i))
    let k := fun i => j (g i)-m (g i)
    have hk : WI Z k :=
      Read.two (a:=fun i => j (g i)) (b:=fun i => m (g i)) Two.nsub (hj.pull g) (hm.pull g)
    have hl : ∀ i, k i < (ys (f (g i))).length := by
      intro i
      have := he (g i)
      simp only [List.length_append] at this
      have hr := hu i
      unfold k m at *
      omega
    have hp : Ok ((K.pre f).pre g) (fun i => (ys (f (g i)))[k i]'(hl i)) :=
      hy.2 (f ∘ₚ g) k hk hl
    exact hp.congr fun i => (List.getElem_append_right (hu i)).symm

theorem finRange {n : X.dom → Nat} (hn : WI X n) :
    Ok (kFin X n).seq (fun i => List.finRange (n i)) := by
  apply Ok.seq
  · simpa using hn
  intro Y f j hj he
  change Read Y (fun i => Word.count ((List.finRange (n (f i)))[j i]'(he i)).val)
  exact hj.change fun i => by simp

theorem range {n : X.dom → Nat} (hn : WI X n) :
    Ok (kNat X).seq (fun i => List.range (n i)) := by
  apply Ok.seq
  · simpa using hn
  intro Y f j hj he
  change Read Y (fun i => Word.count ((List.range (n (f i)))[j i]'(he i)))
  exact hj.change fun i => by simp
end Ok
end ConstrainedForest.PT
