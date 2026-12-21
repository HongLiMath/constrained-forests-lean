import Main
/-! Proper Boolean requirements on an arbitrary finite ground set.
No algebraic extension of the zero sets is assumed. -/
set_option autoImplicit false
namespace ConstrainedForest

abbrev BSet (α : Type) := α → Bool
namespace BSet
variable {α : Type}
def all : BSet α := fun _ => true
def nil : BSet α := fun _ => false
def cup (S T : BSet α) : BSet α := fun v => S v || T v
def cap (S T : BSet α) : BSet α := fun v => S v && T v
def diff (S T : BSet α) : BSet α := fun v => S v && !(T v)
def compl (S : BSet α) : BSet α := fun v => !(S v)
def sub (S T : BSet α) : Prop := ∀ v, S v = true → T v = true
def disj (S T : BSet α) : Prop := ∀ v, S v = true → T v = false

theorem ext {S T : BSet α} (h : ∀ v, S v = true ↔ T v = true) : S = T := by
  funext v
  have he := h v
  cases h1 : S v <;> cases h2 : T v <;> grind

theorem sub_refl (S : BSet α) : sub S S := fun _ h => h

theorem sub_trans {A B C : BSet α} (h : sub A B) (k : sub B C) : sub A C :=
  fun v hv => k v (h v hv)

theorem diff_union {S T : BSet α} (h : sub T S) : cup T (diff S T) = S := by
  funext v
  have hv := h v
  unfold cup diff
  cases h₁ : T v <;> cases h₂ : S v <;> simp_all

theorem diff_compl {S T : BSet α} (h : sub T S) : cup T (compl S) = compl (diff S T) := by
  funext v
  have hv := h v
  unfold cup diff compl
  cases h₁ : T v <;> cases h₂ : S v <;> simp_all

theorem nested {A B C : BSet α} (h : sub A B) (k : sub B C) :
    diff (diff C A) (diff B A) = diff C B := by
  funext v
  have hv := h v
  have kv := k v
  unfold diff
  cases h₁ : A v <;> cases h₂ : B v <;> cases h₃ : C v <;> simp_all

theorem disj_symm {A B : BSet α} (h : disj A B) : disj B A := by
  intro v hv
  have := h v
  grind

theorem cup_comm (A B : BSet α) : cup A B = cup B A := by
  funext v
  exact Bool.or_comm _ _

theorem cap_comm (A B : BSet α) : cap A B = cap B A := by
  funext v
  exact Bool.and_comm _ _
end BSet

theorem mem_all {n : Nat} (v : Fin n) : v ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  refine ⟨v.val, by rw [List.length_finRange]; exact v.isLt, ?_⟩
  rw [List.getElem_finRange]
  rfl

open BSet
structure Proper {α : Type} (f : BSet α → Bool) : Prop where
  full : f all = false
  symm : ∀ S, f (compl S) = f S
  union : ∀ {S T}, disj S T → f S = false → f T = false → f (cup S T) = false

theorem Instance.proper (I : Instance) : Proper I.f :=
  ⟨I.full, I.symmetry, fun {_ _} h => I.unionZero _ _ h⟩

namespace Proper
variable {α β : Type} {f : BSet α → Bool} (P : Proper f)
include P

theorem empty : f nil = false := by
  change f (compl all) = false
  rw [P.symm, P.full]

/-- Equation (1), including both directions. -/
theorem remove {Z S : BSet α} (hz : f Z = false) (h : sub Z S) :
    f (diff S Z) = f S := by
  have fw : f (diff S Z) = false → f S = false := by
    intro hd
    have hu := P.union (S:=Z) (T:=diff S Z)
      (fun v hv => by simp [diff,hv]) hz hd
    rwa [diff_union h] at hu
  have bw : f S = false → f (diff S Z) = false := by
    intro hs
    have hu := P.union (S:=Z) (T:=compl S)
      (fun v hv => by simp [compl,h v hv]) hz (by rw [P.symm,hs])
    rwa [diff_compl h, P.symm] at hu
  cases ha : f (diff S Z) <;> cases hb : f S <;> grind

theorem add {Z S : BSet α} (hz : f Z = false) (h : disj Z S) :
    f (cup Z S) = f S := by
  have hsub : sub Z (cup Z S) := by intro v hv; simp [cup,hv]
  have he : diff (cup Z S) Z = S := by
    funext v
    cases hv : Z v with
    | false => simp [diff,cup,hv]
    | true => simp [diff,cup,hv,h v hv]
  have hr := P.remove hz hsub
  rwa [he,eq_comm] at hr

/-- Sections 1 and 10. Three nested sets give the two-out-of-three rule
for zero differences. -/
theorem intervals {A B C : BSet α} (h : sub A B) (k : sub B C) :
    (f (diff B A) = false → f (diff C A) = f (diff C B)) ∧
    (f (diff C B) = false → f (diff C A) = f (diff B A)) := by
  have hd : disj (diff B A) (diff C B) := by
    intro v hv
    simp only [diff,Bool.and_eq_true] at hv
    simp [diff,hv.1]
  have hcu : cup (diff B A) (diff C B) = diff C A := by
    rw [← nested h k]
    apply diff_union
    intro v hv
    simp only [diff,Bool.and_eq_true] at hv ⊢
    exact ⟨k v hv.1,hv.2⟩
  constructor
  · intro h0
    rw [← hcu,P.add h0 hd]
  · intro h0
    rw [← hcu,cup_comm,P.add h0 (disj_symm hd)]

theorem pull (p : α → β) : Proper (fun S : BSet β => f (fun v => S (p v))) := by
  constructor
  · exact P.full
  · exact fun S => P.symm (fun v => S (p v))
  · exact fun h hS hT => P.union (fun v => h (p v)) hS hT

theorem restrict {U : BSet α} (hu : f U = false) :
    Proper (fun S => f (cap U S)) := by
  constructor
  · have he : cap U all = U := by funext v; simp [cap,all]
    simpa only [he] using hu
  · intro S
    change f (cap U (compl S)) = f (cap U S)
    have h0 : f (compl U) = false := by rw [P.symm,hu]
    have subc : sub (compl U) (compl (cap U S)) := by
      intro v hv
      simp [compl] at hv
      simp [compl,cap,hv]
    have eq : cap U (compl S) = diff (compl (cap U S)) (compl U) := by
      funext v
      cases hv : U v <;> simp [cap,compl,diff,hv]
    rw [eq,P.remove h0 subc,P.symm]
  · intro S T h hs ht
    have hu' : disj (cap U S) (cap U T) := by
      intro v hv
      simp [cap] at hv
      simp [cap,h v hv.2]
    have eq : cap U (cup S T) = cup (cap U S) (cap U T) := by
      funext v
      cases hv : U v <;> simp [cap,cup,hv]
    change f (cap U (cup S T)) = false
    rw [eq]
    exact P.union hu' hs ht

theorem either {g : BSet α → Bool} (Q : Proper g) :
    Proper (fun S => f S || g S) := by
  constructor
  · simp [P.full,Q.full]
  · intro S
    simp [P.symm,Q.symm]
  · intro S T h hs ht
    simp only [Bool.or_eq_false_iff] at hs ht ⊢
    exact ⟨P.union h hs.1 ht.1,Q.union h hs.2 ht.2⟩

end Proper
end ConstrainedForest
