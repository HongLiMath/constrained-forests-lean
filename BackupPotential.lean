import AttachmentCount
/-! The first occupied child at a large merger is free. Further
occupied children caused by reserve links are charged by telescoping
the number of surplus entering endpoints. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Off BSet Kruskal
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {q : Branch I.n}
    {xs : List (Link I)}

theorem surplus_step (xs : List (Link I)) (hl : q.Legal) (b : Bool) :
    (if b then occupied xs q else 0) + rs q.kids (crowd xs) ≤
      ind b + 2*branchesAt xs q + crowd xs q.top := by
  unfold crowd
  rw [rs_sub,arrivals_cut xs hl]
  have hn := children_active xs hl
  have ha := active_covers xs q
  have ht := ind_le (hasEntry xs q.top)
  cases b <;> simp only [ind_false,ind_true,Bool.false_eq_true,↓reduceIte] <;> grind

theorem local_total (h : H.Priced d)
    (hs : ∀ i ∈ xs, both H.P i.src i.dst = true) :
    rs (H.book d) (fun q => q.p*branchesAt xs q) = rs xs (Link.price H d) := by
  simp only [branchesAt,← rs_smul]
  rw [rs_swap (H.book d) xs (fun q e => q.p*ind (e.localAt q))]
  apply rs_congr
  intro e he
  have ht := owner_sum h.coarse (f:=id) rfl e.src e.dst
  rw [hs e he,ind_true,Rat.mul_one] at ht
  exact ht

variable (H d) (xs)
def occupationBill := rs (H.book d) (fun q => H.majorPrice d q*occupied xs q)
variable {H d xs}
theorem Priced.backup_potential (h : H.Priced d)
    (hs : ∀ i ∈ xs, both H.P i.src i.dst = true) :
    H.occupationBill d xs ≤ H.bigCount d + 2*rs xs (Link.price H d) := by
  have hz : crowd xs H.P = 0 := by
    apply crowd_empty
    intro i hi
    obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp (hs _ hi)
    simp [Link.across,ha,hb]
  have ht := potential_sum (a:=fun q => if H.large d q then occupied xs q else 0)
    (b:=fun q => ind (H.large d q)+2*branchesAt xs q)
    h.coarse (crowd_nn xs) hz
    (fun q hq => surplus_step xs (h.coarse.member q hq).2.1 _)
  dsimp only at ht
  rw [occupationBill,bigCount,← local_total h hs,← rs_smul,← rs_add]
  apply Rat.le_trans _ (Rat.le_trans ht _)
  · apply rs_mono
    intro q _
    unfold majorPrice
    cases H.large d q <;> simp [Rat.le_refl]
  · apply rs_mono
    intro q _
    unfold majorPrice
    cases H.large d q <;> simp <;> grind

theorem Priced.original_occupation (h : H.Priced d) (xs : List (Link I)) :
    H.occupationBill d xs ≤ rs xs (H.entryFee d) := by
  unfold entryFee occupationBill
  rw [rs_swap xs (H.book d) (fun e q => H.majorPrice d q * ind (e.enters q))]
  apply rs_mono
  intro q hq
  rw [rs_smul]
  exact Rat.mul_le_mul_of_nonneg_left (occupied_arrivals xs (h.coarse.member _ hq).2.1)
    (h.major_nn hq)
end ConstrainedForest.Instance.TrailSystem
