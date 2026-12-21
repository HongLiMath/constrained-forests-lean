import GridRows
import Pruning
/-! Quotients keep the original edge indices. A contracted internal
edge becomes a loop. Unused vertex names have zero requirement. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def quotient (p : Fin I.n → Fin I.n) (c : I.Point) (hc : ∀ e, 0 ≤ c e) : Instance where
  n := I.n
  m := I.m
  left e := p (I.left e)
  right e := p (I.right e)
  price := c
  nonneg := hc
  f S := I.f (fun v => S (p v))
  full := I.full
  symmetry S := I.symmetry (fun v => S (p v))
  unionZero _ _ hd h k := I.unionZero _ _ (fun v => hd (p v)) h k

def pull (p : Fin I.n → Fin I.n) (S : I.Cut) : I.Cut := fun v => S (p v)

variable (p : Fin I.n → Fin I.n) (c : I.Point) (hc : ∀ e, 0 ≤ c e)

def pullPacking {l : Nat} (P : (I.quotient p c hc).Packing l) : I.Packing l where
  part i := I.pull p (P.part i)
  required := P.required
  unique i j v := P.unique i j (p v)

def liftRow (r : (I.quotient p c hc).Row) : I.Row :=
  ⟨r.coeff,r.rhs,r.small,r.positive⟩

theorem lift_paper {r : (I.quotient p c hc).Row}
    (h : (I.quotient p c hc).PaperRow r) : I.PaperRow (I.liftRow p c hc r) := by
  cases h with
  | cut S h => exact .cut (I.pull p S) h
  | triple P => exact .triple (I.pullPacking p c hc P)
  | incompat P hl => exact .incompat (I.pullPacking p c hc P) hl

theorem lift_dot (r : (I.quotient p c hc).Row) (x : I.Point) :
    (I.liftRow p c hc r).dot x = r.dot x := rfl

theorem lift_violation {r : (I.quotient p c hc).Row} {x : I.Point}
    (h : r.violated x) : (I.liftRow p c hc r).violated x := h

def squash (U : I.Cut) (a : Fin I.n) (v : Fin I.n) : Fin I.n :=
  if U v then a else v

theorem pulled_side (U S : I.Cut) (a : Fin I.n) (h : ∀ v, U v = true → S v = S a) :
    I.pull (I.squash U a) S = S := by
  funext v
  unfold pull squash
  split
  · exact (h v ‹_›).symm
  · rfl

theorem singleton_inside {U : I.Cut} {a v : Fin I.n}
    (ha : U a = true) (hv : U v = true) :
    I.pull (I.squash U a) (Proper.singleton v) = if v = a then U else nil := by
  by_cases he : v = a
  · subst v
    rw [if_pos rfl]
    funext x
    cases hx : U x with
    | true => simp [pull,squash,Proper.singleton,hx]
    | false =>
      have hne : x ≠ a := by intro h; subst x; grind
      have hn : (x == a) = false := by simp [hne]
      simp [pull,squash,Proper.singleton,hx,hn]
  · rw [if_neg he]
    funext x
    have hav : (a == v) = false := by simp [Ne.symm he]
    cases hx : U x with
    | true => simp [pull,squash,Proper.singleton,hx,hav,nil]
    | false =>
      have hne : x ≠ v := by intro h; subst x; grind
      have hn : (x == v) = false := by simp [hne]
      simp [pull,squash,Proper.singleton,hx,hn,nil]

theorem singleton_outside {U : I.Cut} {a v : Fin I.n}
    (ha : U a = true) (hv : U v = false) :
    I.pull (I.squash U a) (Proper.singleton v) = Proper.singleton v := by
  apply I.pulled_side
  intro w hw
  have hn : w ≠ v := by intro h; subst w; grind
  have hn' : a ≠ v := by intro h; subst v; grind
  have h1 : (w == v) = false := by simp [hn]
  have h2 : (a == v) = false := by simp [hn']
  simp [Proper.singleton,h1,h2]

theorem count_terminals :
    (I.terminals:Rat) = rs (List.finRange I.n) (fun v => ind (Proper.terminal I.f v)) :=
  (rs_ind _ _).symm

theorem terminal_quotient {U : I.Cut} {a : Fin I.n}
    (ha : U a = true) (hz : I.f U = false) (v : Fin I.n) :
    Proper.terminal (I.quotient (I.squash U a) c hc).f v =
      if U v then false else Proper.terminal I.f v := by
  change I.f (I.pull (I.squash U a) (Proper.singleton v)) = _
  cases hv : U v with
  | false => rw [I.singleton_outside ha hv]; rfl
  | true =>
    rw [I.singleton_inside ha hv]
    split
    · exact hz
    · exact I.proper.empty

theorem terminal_drop {U : I.Cut} {a b : Fin I.n}
    (ha : U a = true) (hb : U b = true) (hne : a ≠ b)
    (hta : Proper.terminal I.f a = true) (htb : Proper.terminal I.f b = true)
    (hz : I.f U = false) :
    (I.quotient (I.squash U a) c hc).terminals + 2 ≤ I.terminals := by
  let J := I.quotient (I.squash U a) c hc
  let loss := fun v : Fin I.n => ind (Proper.terminal I.f v) - ind (Proper.terminal J.f v)
  have hmem : ∀ v, loss v = if U v then ind (Proper.terminal I.f v) else 0 := by
    intro v
    unfold loss J
    rw [I.terminal_quotient c hc ha hz]
    cases U v <;> simp <;> grind
  have h0 : ∀ v, 0 ≤ loss v := by
    intro v
    rw [hmem]
    split
    · exact ind_nonneg _
    · exact Rat.le_refl
  have h2 := rs_two hne h0
  rw [hmem a, hmem b,ha,hb,hta,htb] at h2
  have hsum : rs (List.finRange I.n) loss = (I.terminals:Rat) - (J.terminals:Rat) := by
    rw [I.count_terminals,J.count_terminals]
    exact rs_sub _ _ _
  rw [hsum] at h2
  have hle : ((J.terminals+2:Nat):Rat) ≤ (I.terminals:Rat) := by
    rw [Rat.natCast_add]
    simp only [if_true,ind_true] at h2
    grind
  exact Rat.natCast_le_natCast.mp hle

def restricted (U : I.Cut) (hu : I.f U = false) : Instance where
  n := I.n
  m := I.m
  left := I.left
  right := I.right
  price := I.price
  nonneg := I.nonneg
  f S := I.f (cap U S)
  full := (I.proper.restrict hu).full
  symmetry := (I.proper.restrict hu).symm
  unionZero _ _ h := (I.proper.restrict hu).union h

theorem restricted_feasible {U : I.Cut} {hu : I.f U = false} {F : I.Edges} :
    (I.restricted U hu).feasible F ↔ ∀ S, I.misses F S → I.f (cap U S) = false :=
  (I.restricted U hu).feasible_cuts F

end ConstrainedForest.Instance
