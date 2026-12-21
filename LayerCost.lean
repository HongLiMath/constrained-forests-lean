import LayerCredit
/-! Summing the improvement test over all partitions. -/
set_option autoImplicit false
namespace ConstrainedForest.Anchors
open Planar Kruskal
variable {α : Type} {n : Nat} (A : Anchors α n) {E : List (Leg α)} {s : Rat}

theorem layer_price (hd : Padded A.P A.u) (hs : 0 < s)
    (he : ∀ e ∈ E, A.Local s e) :
    ∃ F, A.Valid F ∧ rs E (A.cost F) ≤ 320060*span E := by
  obtain ⟨F,hf,hm⟩ := A.minimize E
  obtain ⟨Q,hq,hk⟩ := hd s hs
  have hr : ∀ r ∈ rolls, rs E (Repaint.credit A F (Q r)) ≤ 160030*span E := by
    intro r _
    obtain ⟨B⟩ := A.repaint_exists hs (Q r) (hq r)
    exact B.layer_credit hs hf he hm
  have hc : ∀ e ∈ E, rs rolls (fun r => Repaint.credit A F (Q r) e) = 2744*A.cost F e := by
    intro e _
    unfold Repaint.credit
    rw [rs_mul,hk _ (A.member e.x)]
  have ht := rs_mono (g:=fun _ => 160030*span E) hr
  rw [rolls_total] at ht
  have sw : rs rolls (fun r => rs E (Repaint.credit A F (Q r))) =
      rs E (fun e => rs rolls (fun r => Repaint.credit A F (Q r) e)) :=
    rs_swap _ _ (fun r e => Repaint.credit A F (Q r) e)
  rw [sw,rs_congr hc,rs_smul] at ht
  have hn : 0 ≤ span E := rs_nonneg (fun e h => A.length_nn (he _ h).1)
  exact ⟨F,hf,(show ∀ z l : Rat, 0 ≤ l → 2744*z ≤ 4096*(160030*l) → z ≤ 320060*l
    by intros; grind) _ _ hn ht⟩
end ConstrainedForest.Anchors
