import SubcutBound
/-! Linear identities for adding local charges on a subtree. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


variable {D X Y Z : Mask n}

def belowList (L : Book n) (A : Mask n) := L.filter (fun q => coveredBy q.top A)

theorem belowList_iff : q ∈ belowList L A ↔ q ∈ L ∧ sub q.top A := by
  rw [belowList,List.mem_filter,covered_iff]

theorem branch_as (L : Book n) (A : Mask n) (f : Branch n → Rat) :
    branchSum L A f = rs (belowList L A) f := by
  rw [branchSum,belowList,rs_filter]
  apply rs_congr
  intro q _
  cases coveredBy q.top A <;> simp [Rat.zero_mul,Rat.one_mul]

theorem branch_add (L : Book n) (A : Mask n) (f g : Branch n → Rat) :
    branchSum L A (fun q => f q+g q) = branchSum L A f + branchSum L A g := by
  simp only [branch_as,rs_add]

theorem branch_swap {α : Type} (L : Book n) (A : Mask n) (Y : List α) (f : Branch n → α → Rat) :
    branchSum L A (fun q => rs Y (f q)) = rs Y (fun i => branchSum L A (fun q => f q i)) := by
  simp only [branch_as]
  exact rs_swap _ _ f

theorem branch_le {f g : Branch n → Rat} (h : ∀ q ∈ L, sub q.top A → f q ≤ g q) :
    branchSum L A f ≤ branchSum L A g := by
  rw [branch_as,branch_as]
  exact rs_mono (fun _ hh => h _ (belowList_iff.mp hh).1 (belowList_iff.mp hh).2)

theorem branch_erase (L : Book n) (A : Mask n) (hd : L.Nodup)
    (hq : q ∈ L) (hs : sub q.top A) (f : Branch n → Rat) :
    branchSum L A (fun r => if r=q then 0 else f r) + f q = branchSum L A f := by
  rw [branch_as,branch_as]
  have hv : rs (belowList L A) (fun r => if r=q then f r else 0) = f q := by
    rw [rs_single (show (belowList L A).Nodup from hd.filter _) (belowList_iff.mpr ⟨hq,hs⟩)]
    · simp
    · intro _ _ hn;simp [hn]
  rw [←hv,←rs_add]
  apply rs_congr
  intro r _
  split <;> simp
end ConstrainedForest.Strata
