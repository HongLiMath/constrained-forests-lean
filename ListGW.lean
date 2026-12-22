import AuxiliaryGW
/-! An explicit two-times-fractional bound for purchasable links with arbitrary labels. -/
set_option autoImplicit false
namespace ConstrainedForest.Restore
open BSet FG
variable {α : Type} {n : Nat} {d : BSet (Fin n) → Bool} (h : Proper d)


variable {D : List α} {e : α → Edge (Fin n)} {p y : α → Rat}
theorem listed (hp : ∀ a ∈ D, 0 ≤ p a) (hy : ∀ a ∈ D, 0 ≤ y a)
    (hf : ∀ X, d X=true → 1 ≤ Circular.mass D e y X) :
    let S := buy D e p h
    InSet D S ∧ (∀ X, Stable (S.map e) X → d X=false) ∧
      rs S p ≤ 2*rs D (fun a => y a*p a) := by
  let I := net D e p h
  let b : I.Point := fun i => y (D.get i)
  have hi : I.Fractional b := by
    intro X hx
    rw [I.capY_sum]
    have ht := hf X hx
    rw [Circular.mass,← Rect.indexed] at ht
    exact ht
  obtain ⟨hr,hc⟩ := round_spec I hi (fun i => hy _ (List.get_mem D i))
  refine ⟨buy_sub h,?_,?_⟩
  · intro X hu
    apply Bool.eq_false_iff.mpr
    intro hx
    obtain ⟨i,hi,hh⟩ := hr X hx
    exact hh (hu (e (D.get i)) (List.mem_map.mpr ⟨_,List.mem_map.mpr
      ⟨i,List.mem_filter.mpr ⟨mem_all _,hi⟩,rfl⟩,rfl⟩))
  · rw [buy_price h hp,← Rect.indexed]
    have he : pairCost b I.price=rs (List.finRange D.length) (fun i => y (D.get i)*p (D.get i)) := by
      apply rs_congr
      intro i _
      change _ * safe p (D.get i)=_
      rw [safe,if_pos (hp _ (List.get_mem D i))]
    rw [he] at hc
    exact hc

#print axioms listed
end ConstrainedForest.Restore
