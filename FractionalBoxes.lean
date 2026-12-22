import ColorCost
/-! A comparison list for every collection of fractionally hit rectangles, with cost factor three. -/
set_option autoImplicit false
namespace ConstrainedForest.Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c w : α → Rat)

def Hits (R : List Box) := ∀ B ∈ R, ∃ p ∈ P, hit x y B p=true

variable {P x y c w} {a p : α} {S T : List α} {k n i j : Nat}

variable {R : List Box}
theorem comparison (ha : Asinowski) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hf : ∀ B ∈ R, 1 ≤ rs P (fun p => w p*ind (hit x y B p))) (c : α → Rat) :
    ∃ T, (∀ p ∈ T, p ∈ P) ∧ Hits T x y R ∧ rs T c ≤ 3*rs P (fun p => w p*c p) := by
  obtain ⟨k,hk,S,hs,he⟩ := multiplicities hw
  let u := fun i => x (S.get i)
  let v := fun i => y (S.get i)
  obtain ⟨b,hb⟩ := color ha hk u v
  obtain ⟨j,hj⟩ := cheapest b hk (fun i => c (S.get i))
  refine ⟨(classList b j).map S.get,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact hs _ (List.get_mem _ _)
  · intro B hB
    have hl : 3*k ≤ ((List.finRange S.length).filter (hit u v B)).length := by
      apply three_copies (hf B hB)
      rw [← rs_ind]
      exact (indexed S (fun p => ind (hit x y B p))).trans (he _)
    obtain ⟨i,hi,hi'⟩ := hb B hl j
    exact ⟨S.get i,List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨mem_all i,decide_eq_true hi'⟩,rfl⟩,hi⟩
  · rw [rs_map]
    apply from_class hk
    rw [← he,← indexed S c]
    exact hj

#print axioms comparison
end ConstrainedForest.Rect
