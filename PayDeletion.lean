import ThirdRecovery
/-! Keep the unselected tree and restore at most two thirds of the full selected price. -/
set_option autoImplicit false
namespace ConstrainedForest.Restore
open BSet FG
variable {n : Nat} (V : List (Fin n)) (T S C : Graph (Fin n))
    {d : BSet (Fin n) → Bool} (hd : Proper d) (p v : Edge (Fin n) → Rat)

def remaining (T D : Graph (Fin n)) := T.filter (fun i => !decide (i ∈ D))
def save (D : Graph (Fin n)) :=
  remaining T D ++ recover hd D (S++remaining T D) v

variable {V T S C hd p v} {q : Nat} {D : Graph (Fin n)}

theorem delete_split (hs : Subfamily T D) (hv : ∀ a ∈ T, 0 ≤ v a) :
    rs (remaining T D) v + rs D v ≤ rs T v := by
  have hi : InSet (T.filter (fun a => decide (a ∈ D))) D :=
    fun _ ha => List.mem_filter.mpr ⟨hs.incl _ ha,decide_eq_true ha⟩
  have hl := rs_included hs.unique hi (fun a ha => hv _ (List.mem_filter.mp ha).1)
  have he := rs_parts T (fun a => decide (a ∈ D)) v
  unfold remaining
  exact (show ∀ a b c d : Rat, b ≤ c → d=c+a → a+b ≤ d by intros;grind) _ _ _ _ hl he

theorem restore_cost (hd : Proper d) (hs : Subfamily T D) (hv : ∀ a ∈ T, 0 ≤ v a)
    (hf : ∀ X, d X=true → Stable S X → Stable (remaining T D) X → 3 ≤ width D X) :
    let U := save T S hd v D
    InSet T U ∧ (∀ X, Stable S X → Stable U X → d X=false) ∧
      3*rs U v + rs D v ≤ 3*rs T v := by
  obtain ⟨h1,h2,h3⟩ := recovered hd (G:=S++remaining T D) (D:=D)
    (fun i hi => hv _ (hs.incl _ hi)) (fun X hx hh =>
      hf X hx (hh.subset fun _ hi => List.mem_append.mpr (.inl hi))
        (hh.subset fun _ hi => List.mem_append.mpr (.inr hi)))
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact (List.mem_filter.mp hi).1
    · exact hs.incl _ (h1 _ hi)
  · intro X hx hu
    apply h2 X _ (hu.subset (fun _ hi => List.mem_append.mpr (.inr hi)))
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact hx _ hi
    · exact hu _ (List.mem_append.mpr (.inl hi))
  · rw [save,rs_append]
    exact (show ∀ a b c d : Rat, a+b ≤ d → 3*c ≤ 2*b → 3*(a+c)+b ≤ 3*d by intros;grind)
      _ _ _ _ (delete_split hs hv) h3
end ConstrainedForest.Restore
