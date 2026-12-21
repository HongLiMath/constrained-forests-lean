import Charges
/-! Exact price identity and positivity of the non-root terms. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Kruskal
variable {I : Instance} {H : I.TrailSystem}
namespace Protected
variable (h : H.Protected)
include h
theorem end_excess (B : Group I.n) (ho : One H.P B) : H.excess B = H.r₀-2 := by
  obtain ⟨a,_,ha,_⟩ := h.pair
  have hs : ∀ u, H.P u = true → B.cell a u = true := fun _ hu => ho _ _ ha hu
  have he : diff H.P (B.cell a) = nil := by
    funext u
    cases hu : H.P u with
    | false => simp [diff,hu,nil]
    | true => simp [diff,hu,hs u hu,nil]
  rw [excess,totalDegree,B.remove_cell ha,he,B.cellSum_empty,Rat.zero_add,
    B.rank_one ha hs,Rat.mul_one,H.degree_agree h.complete (Y:=all) hs]
  rfl

theorem proper_excess {d : Table I.n} {q : Merge I.n} (hl : Least H.P d q) :
    0 ≤ H.excess q.B := by
  have he : 2*q.B.rank H.P ≤ H.totalDegree q.B := by
    unfold Blocks.rank mass totalDegree Blocks.cellSum
    rw [← rs_smul]
    apply rs_mono
    intro u _
    cases hu : q.B.onto H.P u with
    | false => rw [ind_false,Rat.mul_zero,Rat.zero_mul]; exact Rat.le_refl
    | true =>
      obtain ⟨x,hx,hr⟩ := q.B.onto_iff.mp hu
      rw [ind_true,Rat.mul_one,Rat.one_mul]
      have h1 : q.B.cell u x = true := q.B.rep_eq.mp (by rw [← hr,q.B.rep_rep])
      refine h.lower _ ⟨⟨x,hx,h1⟩,?_⟩
      cases ha : q.B.cell u q.a with
      | false => exact ⟨q.a,hl.left,ha⟩
      | true => exact ⟨q.b,hl.right,by rw [q.B.congr _ _ ha]; exact hl.fresh⟩
  exact (show ∀ x y : Rat, x ≤ y → 0 ≤ y-x by intros; grind) _ _ he

theorem gaps_nonnegative {d : Table I.n} (hn : Nonneg H.P d)
    {f : Rat → Rat} (hf : MonoOn f) : 0 ≤ H.gaps d f :=
  (run_spec _ _).increments_nonneg (fun _ he => h.proper_excess he) hf Rat.le_refl (fee_nonneg hn)

theorem rounded_identity (d : Table I.n) {f : Rat → Rat} (hf : f 0 = 0) :
    2*(H.bill d f - rs (run H.P d) (fun q => f q.p)) =
      H.gaps d f - f (root H.P d)*(H.r₀-2) := by
  have ht := (run_spec H.P d).telescope H.excess f 0 _ h.end_excess
  rw [hf,Rat.zero_mul,Rat.add_zero,H.move_sum d hf] at ht
  exact ht

theorem price_identity (d : Table I.n) :
    2*(H.bill d id - mst H.P d) =
      H.gaps d id - root H.P d*(H.r₀-2) := h.rounded_identity d (f:=id) rfl

theorem lower_bill {d : Table I.n} (hn : Nonneg H.P d) {l : Rat}
    (hr : H.r₀ ≤ 2+12*l) : mst H.P d - 6*l*root H.P d ≤ H.bill d id := by
  have calc₁ : ∀ m b p r l g : Rat, 0 ≤ p → r ≤ 2+12*l → 0 ≤ g →
      2*(b-m) = g-p*(r-2) → m-6*l*p ≤ b := by
    intro m b p r l g hp hk _ _
    have := Rat.mul_le_mul_of_nonneg_left hk hp
    grind
  exact calc₁ _ _ _ _ _ _ (root_bounds hn).1 hr (h.gaps_nonnegative hn id_mono)
    (h.price_identity d)
end Protected
end ConstrainedForest.Instance.TrailSystem
#print axioms ConstrainedForest.Instance.TrailSystem.Protected.price_identity
