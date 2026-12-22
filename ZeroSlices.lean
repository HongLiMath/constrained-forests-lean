import Regroup
/-! For one fixed cut, the side not containing a block's remaining
component has zero requirement. At a zero block both sides do. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Planar Strata
variable {n : Nat} {P X : Mask n} {f : Mask n → Bool} {V : List (Mask n)}

theorem Strata.unite_cons (A : Mask n) (V : List (Mask n)) :
    unite (A::V) = cup A (unite V) := by
  apply BSet.ext
  intro x
  simp [cup]

theorem Proper.list_slices (h : Proper f) (hd : Division P V)
    (hz : ∀ A ∈ V, f (cap A X) = false) :
    f (cap P X) = false := by
  rw [← hd.united]
  suffices ∀ U, Subfamily V U → f (cap (unite U) X) = false from
    this V ⟨hd.unique,fun _ ha => ha⟩
  intro U
  induction U with
  | nil =>
    have he : cap (unite []) X = BSet.nil := by funext x; simp [unite,cap,BSet.nil]
    rw [he]; exact fun _ => h.empty
  | cons A U ih =>
    intro hu
    have hs : Subfamily V U :=
      ⟨(List.nodup_cons.mp hu.unique).2,fun _ ha => hu.incl _ (List.mem_cons_of_mem _ ha)⟩
    have ha := hu.incl _ List.mem_cons_self
    have hh : disj (cap A X) (cap (unite U) X) := by
      intro x hx
      have h0 : unite U x = false := by
        apply Bool.eq_false_iff.mpr
        intro he
        obtain ⟨B,hb,hv⟩ := in_unite.mp he
        have heq := hd.separate _ ha _ (hs.incl _ hb) x (Bool.and_eq_true _ _ |>.mp hx).1 hv
        exact (List.nodup_cons.mp hu.unique).1 (heq.symm ▸ hb)
      simp [cap,h0]
    have he : cap (unite (A::U)) X = cup (cap A X) (cap (unite U) X) := by
      rw [unite_cons]
      funext x
      unfold cap cup
      grind
    rw [he]
    exact h.union hh (hz _ ha) (ih hs)

def against (X : Mask n) (b : Bool) : Mask n := fun x => X x != b
theorem Proper.flip_slice (h : Proper f) {a b : Bool} (hp : f P = false)
    (hz : f (cap P (against X a)) = false) : f (cap P (against X b)) = false := by
  by_cases he : a=b
  · rwa [← he]
  have hs : sub (cap P (against X a)) P := fun _ hx => (Bool.and_eq_true _ _ |>.mp hx).1
  have ht : cap P (against X b) = diff P (cap P (against X a)) := by
    funext x
    change (P x && (X x != b)) = (P x && !(P x && (X x != a)))
    cases a <;> cases b <;> cases P x <;> cases X x <;> first | rfl | contradiction
  rw [ht,h.remove hz hs,hp]
theorem against_false (X : Mask n) : against X false = X := by funext x; simp [against]
end ConstrainedForest
