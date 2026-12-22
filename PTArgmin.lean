import PTCompiler
import PTTagged
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
def firstMinimum {α : Type} (w : α → Rat) (xs : List α) :=
  xs.find? (fun a => xs.all fun b => decide (w a ≤ w b))

theorem sameMinimum {α : Type} (w : α → Rat) (xs : List α) : firstMinimum w xs = argmin w xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [argmin]
    cases he : argmin w xs with
    | none =>
      have hz := argmin_empty.mp he
      rw [hz]
      simp [firstMinimum]
      exact Rat.le_refl
    | some b =>
      dsimp only
      obtain ⟨hb,hl⟩ := argmin_spec he
      by_cases h : w a ≤ w b
      · have hh : (a::xs).all (fun v => decide (w a ≤ w v)) = true := by
          apply List.all_eq_true.mpr
          intro v hv
          rcases List.mem_cons.mp hv with rfl|hv
          · exact decide_eq_true Rat.le_refl
          · exact decide_eq_true (Rat.le_trans h (hl v hv))
        rw [if_pos h,firstMinimum,List.find?_cons,hh]
      rw [if_neg h]
      have h0 : ¬ (a::xs).all (fun v => decide (w a ≤ w v)) = true := fun z =>
        h (of_decide_eq_true (List.all_eq_true.mp z b (List.mem_cons_of_mem _ hb)))
      have hp : (fun u => (a::xs).all (fun v => decide (w u ≤ w v))) =
          (fun u => xs.all (fun v => decide (w u ≤ w v))) := by
        funext u
        apply Bool.eq_iff_iff.mpr
        rw [List.all_cons,Bool.and_eq_true]
        exact ⟨fun z => z.2,fun z => ⟨decide_eq_true (Rat.le_trans
          (of_decide_eq_true (List.all_eq_true.mp z b hb)) (Rat.le_of_lt (Rat.not_le.mp h))),z⟩⟩
      rw [firstMinimum,List.find?_cons,Bool.eq_false_iff.mpr h0]
      dsimp only
      rw [hp]
      exact ih.trans he

pt_derive firstMinimum

theorem Rules.ConstrainedForest.argmin (X : Scope) (A : X.dom → Type) (K : Kind X A)
    (w : ∀ i, A i → Rat) (hw : Ok (K.arr (kRat X)) w)
    (xs : ∀ i, List (A i)) (hx : Ok K.seq xs) :
    Ok K.opt (fun i => argmin (w i) (xs i)) := by
  apply (Rules.ConstrainedForest.PT.firstMinimum X A K w hw xs hx).congr
  intro i
  exact sameMinimum _ _
end ConstrainedForest.PT
