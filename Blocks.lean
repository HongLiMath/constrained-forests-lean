import Proper
/-! Partition operations, zero-set closure and terminal traces. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

structure Blocks (α : Type) where
  cell : α → BSet α
  refl : ∀ v, cell v v = true
  congr : ∀ v w, cell v w = true → cell v = cell w

namespace Blocks
variable {α β : Type} (C : Blocks α)
def byLabel [DecidableEq β] (p : α → β) : Blocks α where
  cell u v := decide (p u = p v)
  refl := by simp
  congr := by
    intro v w h
    simp at h
    rw [h]

def stable (S : BSet α) : Prop := ∀ v w, C.cell v w = true → S v = S w
def refines (D : Blocks α) : Prop := ∀ v, sub (C.cell v) (D.cell v)

theorem symm {v w : α} (h : C.cell v w = true) : C.cell w v = true := by
  rw [← C.congr v w h, C.refl]

theorem trans {v w t : α} (h : C.cell v w = true) (k : C.cell w t = true) :
    C.cell v t = true := by rw [C.congr v w h,k]

theorem distinct {v w : α} (h : C.cell v w = false) : disj (C.cell v) (C.cell w) := by
  intro u hu
  cases hw : C.cell w u with
  | false => rfl
  | true => have ht := C.trans hu (C.symm hw); grind

theorem stable_cell (v : α) : C.stable (C.cell v) := by
  intro x y h
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun hx => C.trans hx h, fun hy => C.trans hy (C.symm h)⟩

theorem mono {D : Blocks α} (h : C.refines D) {S : BSet α} (k : D.stable S) :
    C.stable S := fun v w hw => k v w (h v w hw)

theorem sub_of_stable {S : BSet α} (hs : C.stable S) {v : α} (hv : S v = true) :
    sub (C.cell v) S := fun w hw => (hs v w hw).symm.trans hv

/-- Only disjoint unions are used. Each recursive call removes the entire
class of the head, even if that class has several later representatives. -/
theorem zero_of_classes {f : BSet α → Bool} (p : Proper f)
    (xs : List α) (S : BSet α) (hs : C.stable S)
    (hmem : ∀ v, S v = true → v ∈ xs)
    (hz : ∀ v, S v = true → f (C.cell v) = false) : f S = false := by
  induction xs generalizing S with
  | nil =>
    have h : S = nil := by
      funext v
      have h' := hmem v
      simp at h'
      exact h'
    rw [h,p.empty]
  | cons v xs ih =>
    cases hv : S v with
    | false =>
      apply ih S hs _ hz
      intro w hw
      have := hmem w hw
      rcases List.mem_cons.mp this with he | he
      · subst w; grind
      · exact he
    | true =>
      rw [← p.remove (hz v hv) (C.sub_of_stable hs hv)]
      apply ih
      · intro x y hxy
        unfold diff
        rw [hs x y hxy,C.stable_cell v x y hxy]
      · intro w hw
        simp [diff] at hw
        rcases List.mem_cons.mp (hmem w hw.1) with he | he
        · subst w; have := C.refl v; simp_all
        · exact he
      · intro w hw
        simp [diff] at hw
        exact hz w hw.1

theorem nonzero_class {n : Nat} (D : Blocks (Fin n)) {f : BSet (Fin n) → Bool}
    (p : Proper f) {S : BSet (Fin n)} (hs : D.stable S) (hn : f S = true) :
    ∃ v, S v = true ∧ f (D.cell v) = true := by
  apply Classical.byContradiction
  intro h
  have hz := D.zero_of_classes p (List.finRange n) S hs (fun v _ => mem_all v)
    (by
      intro v hv
      cases he : f (D.cell v) with
      | false => rfl
      | true => exact False.elim (h ⟨v,hv,he⟩))
  grind

theorem coarsen_zero {n : Nat} (A B : Blocks (Fin n)) (h : A.refines B)
    {f : BSet (Fin n) → Bool} (p : Proper f) (hz : ∀ v, f (A.cell v) = false) :
    ∀ v, f (B.cell v) = false := by
  intro v
  exact A.zero_of_classes p (List.finRange n) (B.cell v)
    (A.mono h (B.stable_cell v)) (fun w _ => mem_all w) (fun w _ => hz w)
end Blocks

namespace Proper
variable {n : Nat} {f : BSet (Fin n) → Bool} (p : Proper f)
def singleton (v : Fin n) : BSet (Fin n) := fun w => w == v
def terminal (f : BSet (Fin n) → Bool) : BSet (Fin n) := fun v => f (singleton v)
include p

theorem zero_without_terminal (S : BSet (Fin n))
    (h : ∀ v, S v = true → f (singleton v) = false) : f S = false := by
  let D : Blocks (Fin n) := Blocks.byLabel id
  apply D.zero_of_classes p (List.finRange n) S _ (fun v _ => mem_all v)
  · intro v hv
    have he : D.cell v = singleton v := by
      apply BSet.ext
      intro w
      simp [D,Blocks.byLabel,singleton]
      exact eq_comm
    rw [he,h v hv]
  · intro v w hvw
    simp [D,Blocks.byLabel] at hvw
    rw [hvw]

theorem has_terminal {S : BSet (Fin n)} (h : f S = true) :
    ∃ v, S v = true ∧ terminal f v = true := by
  apply Classical.byContradiction
  intro he
  have hz := p.zero_without_terminal S (by
    intro v hv
    cases h' : f (singleton v) with
    | true => exact False.elim (he ⟨v,hv,h'⟩)
    | false => rfl)
  grind

theorem trace (S : BSet (Fin n)) : f (cap S (terminal f)) = f S := by
  have hz : f (diff S (terminal f)) = false := by
    apply p.zero_without_terminal
    intro v hv
    simp [diff,terminal] at hv
    exact hv.2
  have subd : sub (diff S (terminal f)) S := by
    intro v hv
    exact (Bool.and_eq_true _ _ |>.mp hv).1
  have he : cap S (terminal f) = diff S (diff S (terminal f)) := by
    funext v
    cases h : S v <;> simp [cap,diff,h]
  rw [he,p.remove hz subd]

theorem trace_congr {S T : BSet (Fin n)}
    (h : ∀ v, terminal f v = true → S v = T v) : f S = f T := by
  have he : cap S (terminal f) = cap T (terminal f) := by
    funext v
    cases ht : terminal f v with
    | false => simp [cap,ht]
    | true => simp [cap,ht,h v ht]
  rw [← p.trace S,← p.trace T,he]

theorem other_terminal {v : Fin n} (hv : terminal f v = true) :
    ∃ w, w ≠ v ∧ terminal f w = true := by
  obtain ⟨w,hw,ht⟩ := p.has_terminal ((p.symm (singleton v)).trans hv)
  simp [compl,singleton] at hw
  exact ⟨w,hw,ht⟩
end Proper

/-- A list of required vertices forms one auxiliary net. -/
def splits {α : Type} (S : BSet α) (R : List α) : Bool :=
  (R.any (fun u => S u)) && (R.any (fun v => !(S v)))

theorem splits_iff {α : Type} {S : BSet α} {R : List α} :
    splits S R = true ↔ (∃ u ∈ R, S u = true) ∧ ∃ v ∈ R, S v = false := by
  simp [splits,List.any_eq_true]

theorem split_proper {α : Type} (R : List α) : Proper (fun S => splits S R) := by
  constructor
  · simp [splits,all]
  · intro S
    apply Bool.eq_iff_iff.mpr
    rw [splits_iff,splits_iff]
    simp [compl,and_comm]
  · intro S T _ hs ht
    cases h : splits (cup S T) R with
    | false => rfl
    | true =>
      obtain ⟨⟨u,hu,h₁⟩,v,hv,h₂⟩ := splits_iff.mp h
      simp [cup] at h₁ h₂
      rcases h₁ with he | he
      · have := (splits_iff (S:=S) (R:=R)).mpr ⟨⟨u,hu,he⟩,v,hv,h₂.1⟩
        grind
      · have := (splits_iff (S:=T) (R:=R)).mpr ⟨⟨u,hu,he⟩,v,hv,h₂.2⟩
        grind

end ConstrainedForest
