import BackupPotential
/-! Split contacts by origin. An original link pays for every
entry, whereas the reserve links pay via the surplus potential. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Off Kruskal
theorem any_partition {α : Type} (xs : List α) (p r : α → Bool) :
    ind (xs.any p) ≤ ind ((xs.filter r).any p) + ind ((xs.filter fun i => !r i).any p) := by
  cases he : xs.any p with
  | false =>
    rw [ind_false,← Rat.zero_add 0]
    exact price_add (ind_nonneg _) (ind_nonneg _)
  | true =>
    obtain ⟨i,hi,hp⟩ := List.any_eq_true.mp he
    cases hr : r i with
    | true =>
      rw [show (xs.filter r).any p = true from
        List.any_eq_true.mpr ⟨_,List.mem_filter.mpr ⟨hi,hr⟩,hp⟩]
      exact (show ∀ x y : Rat, 0 ≤ y → x ≤ x+y by intros; grind) _ _ (ind_nonneg _)
    | false =>
      rw [show (xs.filter fun i => !r i).any p = true from
        List.any_eq_true.mpr ⟨_,List.mem_filter.mpr ⟨hi,by simp [hr]⟩,hp⟩]
      exact (show ∀ x y : Rat, 0 ≤ y → x ≤ y+x by intros; grind) _ _ (ind_nonneg _)

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (S : Choice I)
def allChosen := (H.book d).flatMap S
def entryDebit (i : Link I) := if i.backup then 2*i.price H d else H.entryFee d i

variable {H d S} {M : Engine I} {q : Branch I.n} {e : Link I}
theorem Priced.two_accounts (h : H.Priced d) (xs : List (Link I))
    (hs : ∀ i ∈ xs, both H.P i.src i.dst = true) :
    H.occupationBill d xs ≤ H.bigCount d + rs xs (H.entryDebit d) := by
  let ys := xs.filter Link.backup
  let zs := xs.filter (fun i => !i.backup)
  have hb : H.occupationBill d xs ≤ H.occupationBill d ys + H.occupationBill d zs := by
    rw [occupationBill,occupationBill,occupationBill,← rs_add]
    apply rs_mono
    intro q hq
    rw [← Rat.mul_add]
    apply Rat.mul_le_mul_of_nonneg_left _ (h.major_nn hq)
    rw [occupied,occupied,occupied,← rs_add]
    exact rs_mono (fun _ _ => any_partition xs _ _)
  have hp := h.backup_potential (xs:=ys) (fun _ hi => hs _ (List.mem_filter.mp hi).1)
  have he := price_add hp (h.original_occupation zs)
  rw [Rat.add_assoc] at he
  have ht : 2*rs ys (Link.price H d) + rs zs (H.entryFee d) = rs xs (H.entryDebit d) := by
    rw [← rs_smul,rs_parts xs Link.backup]
    congr 1
    · apply rs_congr
      intro i hi
      rw [entryDebit,if_pos (List.mem_filter.mp hi).2]
    · apply rs_congr
      intro i hi
      have hn : i.backup = false := by simpa using (List.mem_filter.mp hi).2
      simp [entryDebit,hn]
  rw [ht] at he
  exact Rat.le_trans hb he

namespace Acceptable
variable (hs : H.Acceptable d M S) (h : H.Priced d)
include hs h
theorem chosen_local (hq : q ∈ H.book d) (he : e ∈ S q) : e.localAt q = true :=
  (h.aug_local hq (h.allowed_sub hq _ (hs.uses _ hq _ he))).1

theorem internal (he : e ∈ H.allChosen d S) : both H.P e.src e.dst = true := by
  obtain ⟨r,hr,hv⟩ := List.mem_flatMap.mp he
  have hu := up_sub (h.coarse.member _ hr).1
  obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp
    (Bool.and_eq_true _ _ |>.mp (hs.chosen_local h hr hv)).1
  exact (Bool.and_eq_true _ _).mpr ⟨hu _ hx,hu _ hy⟩

theorem entry_payment : rs (H.allChosen d S) (H.entryDebit d) ≤ H.selectionPrice d S := by
  rw [allChosen,rs_flat]
  apply rs_mono
  intro r hr
  apply rs_mono
  intro i hi
  rw [entryDebit,auxFee,(local_fee h.coarse hr (hs.chosen_local h hr hi)).1]
  split
  · exact Rat.le_refl
  · exact (show ∀ a b c : Rat, 0 ≤ a → 0 ≤ c → b ≤ a+b+c by intros; grind)
      _ _ _ (i.premium_nn H d) (h.conflict_nn hr i)

theorem occupation :
    H.occupationBill d (H.allChosen d S) ≤ H.bigCount d + H.selectionPrice d S :=
  Rat.le_trans (h.two_accounts _ (fun _ hi => hs.internal h hi))
    (price_add Rat.le_refl (hs.entry_payment h))
end Acceptable
end Instance.TrailSystem
end ConstrainedForest
