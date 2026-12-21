import Components
/-! The cut and three-part rows and the support of a packing. -/
set_option autoImplicit false
namespace ConstrainedForest

def bit (b : Bool) : Nat := if b then 1 else 0
@[simp] theorem bit_cast (b : Bool) : ((bit b):Rat) = ind b := by cases b <;> rfl
theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide

theorem rs_mono_fin {n : Nat} {f h : Fin n → Rat} (le : ∀ i, f i ≤ h i) :
    rs (List.finRange n) f ≤ rs (List.finRange n) h := rs_mono fun i _ => le i

theorem rs_one {n : Nat} {a : Fin n} {f : Fin n → Rat}
    (hz : ∀ i, i ≠ a → f i = 0) : rs (List.finRange n) f = f a :=
  rs_single nodup_indices (mem_all a) (fun i _ => hz i)

theorem rs_two {n : Nat} {a b : Fin n} (hne : a ≠ b) {f : Fin n → Rat}
    (hf : ∀ i, 0 ≤ f i) : f a + f b ≤ rs (List.finRange n) f := by
  let p := fun i => if i = a then f a else 0
  let q := fun i => if i = b then f b else 0
  have hp : rs (List.finRange n) p = f a := by
    rw [rs_one (a:=a) (by intro i hi; simp [p,hi])]
    simp [p]
  have hq : rs (List.finRange n) q = f b := by
    rw [rs_one (a:=b) (by intro i hi; simp [q,hi])]
    simp [q]
  have hh : rs (List.finRange n) (fun i => p i+q i) ≤ rs (List.finRange n) f := by
    apply rs_mono_fin
    intro i
    have := hf i
    unfold p q
    split <;> split <;> grind
  rwa [rs_add,hp,hq] at hh

namespace Instance
variable (I : Instance)

def cutBit (S : I.Cut) (e : Fin I.m) : Bool := S (I.left e) != S (I.right e)
@[simp] theorem cutBit_iff (S : I.Cut) (e : Fin I.m) :
    I.cutBit S e = true ↔ I.crosses e S := by simp [cutBit,crosses]

def degree (F : I.Edges) (S : I.Cut) : Rat :=
  rs (List.finRange I.m) (fun e => ind (F e)*ind (I.cutBit S e))

theorem degree_ge_one {F : I.Edges} (hf : I.feasible F) {S : I.Cut}
    (hs : I.f S = true) : 1 ≤ I.degree F S := by
  obtain ⟨e,he,hc⟩ := hf S hs
  have hh := rs_ge (xs:=List.finRange I.m) (f:=fun d => ind (F d)*ind (I.cutBit S d))
    (fun d _ => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mem_all e)
  dsimp only at hh
  rwa [he,(I.cutBit_iff _ _).mpr hc,ind_true,Rat.mul_one] at hh

theorem degree_ge_two {F : I.Edges} {S : I.Cut} {e d : Fin I.m}
    (he : F e = true) (hd : F d = true) (hne : e ≠ d)
    (hc : I.cutBit S e = true) (hk : I.cutBit S d = true) :
    2 ≤ I.degree F S := by
  have hh := rs_two hne (f:=fun u => ind (F u)*ind (I.cutBit S u))
    (fun u => Rat.mul_nonneg (ind_nonneg _) (ind_nonneg _))
  dsimp only at hh
  rw [he,hd,hc,hk,ind_true,Rat.mul_one] at hh
  unfold degree
  grind

def integral (F : I.Edges) : I.Point := fun e => ind (F e)

structure Row where
  coeff : Fin I.m → Nat
  rhs : Nat
  small : ∀ e, coeff e ≤ 4
  positive : 0 < rhs

namespace Row
variable {I : Instance} (r : I.Row)
def dot (x : I.Point) : Rat :=
  rs (List.finRange I.m) (fun e => x e*(r.coeff e:Rat))
def Valid : Prop := ∀ F, I.feasible F → (r.rhs : Rat) ≤ r.dot (I.integral F)
def violated (x : I.Point) : Prop := r.dot x < (r.rhs : Rat)
end Row

def cutRow (S : I.Cut) : I.Row :=
  ⟨fun e => bit (I.cutBit S e),1,fun e => Nat.le_trans (bit_le _) (by decide),by decide⟩
theorem cutRow_valid {S : I.Cut} (hs : I.f S = true) : (I.cutRow S).Valid := by
  intro F hf
  simp only [Row.dot,cutRow,bit_cast,integral,Rat.natCast_ofNat]
  exact I.degree_ge_one hf hs

/-- The background may be empty. At most one part contains any given vertex. -/
structure Packing (l : Nat) where
  part : Fin l → I.Cut
  required : ∀ i, I.f (part i) = true
  unique : ∀ i j v, part i v = true → part j v = true → i = j

namespace Packing
variable {I : Instance} {l : Nat} (P : I.Packing l)

def num (e : Fin I.m) : Nat :=
  ((List.finRange l).filter (fun i => I.cutBit (P.part i) e)).length
def hits (e : Fin I.m) : Bool := decide (0 < P.num e)

theorem num_cast (e : Fin I.m) :
    (P.num e:Rat) = rs (List.finRange l) (fun i => ind (I.cutBit (P.part i) e)) :=
  (rs_ind _ _).symm

theorem incidence (v : Fin I.n) :
    rs (List.finRange l) (fun i => ind (P.part i v)) ≤ 1 := by
  by_cases h : ∃ i, P.part i v = true
  · obtain ⟨i,hi⟩ := h
    rw [rs_one (a:=i)]
    · exact ind_le _
    · intro j hj
      cases he : P.part j v with
      | false => rfl
      | true => exact False.elim (hj (P.unique j i v he hi))
  · rw [rs_eq_zero]
    · grind
    · intro i _
      cases he : P.part i v with
      | false => rfl
      | true => exact False.elim (h ⟨i,he⟩)

theorem num_le (e : Fin I.m) : P.num e ≤ 2 := by
  have h : (P.num e:Rat) ≤ 2 := by
    rw [P.num_cast]
    have hp : rs (List.finRange l) (fun i => ind (I.cutBit (P.part i) e)) ≤
        rs (List.finRange l) (fun i => ind (P.part i (I.left e)) + ind (P.part i (I.right e))) := by
      apply rs_mono_fin
      intro i
      unfold cutBit
      cases P.part i (I.left e) <;> cases P.part i (I.right e) <;> simp <;> grind
    rw [rs_add] at hp
    have := P.incidence (I.left e)
    have := P.incidence (I.right e)
    grind
  exact Rat.natCast_le_natCast.mp h

theorem degree_sum (F : I.Edges) :
    rs (List.finRange l) (fun i => I.degree F (P.part i)) =
    rs (List.finRange I.m) (fun e => ind (F e)*(P.num e:Rat)) := by
  unfold degree
  rw [rs_swap (f:=fun i e => ind (F e) * ind (I.cutBit (P.part i) e))]
  apply rs_congr
  intro e _
  rw [P.num_cast,rs_smul]

theorem degree_lower {F : I.Edges} (hf : I.feasible F) :
    (l:Rat) ≤ rs (List.finRange l) (fun i => I.degree F (P.part i)) := by
  have h := rs_mono_fin (f:=fun _ => (1:Rat)) (h:=fun i => I.degree F (P.part i))
    (fun i => I.degree_ge_one hf (P.required i))
  rwa [rs_const,List.length_finRange,Rat.mul_one] at h

def triple (Q : I.Packing 3) : I.Row :=
  ⟨fun e => bit (Q.hits e),2,fun e => Nat.le_trans (bit_le _) (by decide),by decide⟩

theorem triple_valid (Q : I.Packing 3) : Q.triple.Valid := by
  intro F hf
  have h0 := Q.degree_lower hf
  rw [Q.degree_sum] at h0
  let touched := fun e => F e && Q.hits e
  have h1 : rs (List.finRange I.m) (fun e => ind (F e)*(Q.num e:Rat)) ≤
      rs (List.finRange I.m) (fun e => 2*ind (touched e)) := by
    apply rs_mono_fin
    intro e
    have hn := Q.num_le e
    unfold touched hits
    have hcases : Q.num e = 0 ∨ Q.num e = 1 ∨ Q.num e = 2 := by omega
    rcases hcases with h | h | h <;> cases F e <;> rw [h] <;> decide +kernel
  rw [rs_smul,rs_ind] at h1
  let a := ((List.finRange I.m).filter touched).length
  have h2 : ((3:Nat):Rat) ≤ ((2*a:Nat):Rat) := by
    rw [Rat.natCast_mul]
    exact Rat.le_trans h0 h1
  have h3 := Rat.natCast_le_natCast.mp h2
  have h4 : 2 ≤ a := by omega
  have h5 : Q.triple.dot (I.integral F) = (a:Rat) := by
    unfold a
    rw [← rs_ind]
    apply rs_congr
    intro e _
    simp only [triple,integral,touched,bit_cast]
    cases F e <;> cases Q.hits e <;> simp
  rw [h5]
  exact Rat.natCast_le_natCast.mpr h4
end Packing
end Instance
end ConstrainedForest
