import IndividualCredits
/-! Separate the owner from all the vetoes. The union bound need not exclude the owner's own veto charge. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
open FG
variable {α β γ : Type} {X Y : List α} {i k : α} {q : γ}
    {m : Law β} {r : α → Law β} {ρ : Rat} {s : α → Option β}

namespace Offers
variable [DecidableEq α] {A : Offers α β γ}
    (hd : A.slots.Nodup) (hv : ∀ i ∈ A.slots, (r i).Valid) (hp : 0<ρ) (hu : ρ<1)
include hd hv

theorem isolate (hi : i ∈ A.slots) (q : γ) (ρ : Rat) :
    miss A.slots (A.fails i q) (fun k => thin ρ (r k)) =
      miss (without A.slots i) (A.fails i q) (fun k => thin ρ (r k))*ρ := by
  rw [miss,mult_omit hd hi,miss]
  congr 1
  simp only [fails,if_true,thin_hit (hv _ hi)]

include hp hu in
theorem margin (hi : i ∈ A.slots)
    (hm : ρ*rs A.slots (fun k => (r k).event (A.veto i q k)) ≤ 1/1000) :
    (999/1000)*ρ ≤ miss A.slots (A.fails i q) (fun k => thin ρ (r k)) := by
  rw [isolate hd hv hi q]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt hp)
  have he := without_sub hd i
  have hv' : ∀ k ∈ without A.slots i, (thin ρ (r k)).Valid :=
    fun k hk => (hv _ (he.incl k hk)).thin_ok hp hu
  apply Rat.le_trans _ (miss_lower hv' (A.fails i q))
  have hs : rs (without A.slots i) (fun k => (thin ρ (r k)).event (A.fails i q k)) =
      ρ*rs (without A.slots i) (fun k => (r k).event (A.veto i q k)) := by
    rw [←rs_smul]
    apply rs_congr
    intro k hk
    have hn := (mem_without.mp hk).2
    have hf : A.fails i q k=offBit (A.veto i q k) := by funext x; simp [fails,hn]
    rw [hf,thin_event]
  have ht := rs_included he.unique he.incl (f:=fun k => (r k).event (A.veto i q k))
    (fun k hk => (hv k hk).lower fun _ _ => ind_nonneg _)
  rw [hs]
  exact (show ∀ z : Rat, z ≤ 1/1000 → 999/1000 ≤ 1-z by intros;grind) _
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt hp)) hm)

include hp hu in
theorem guaranteed (hi : i ∈ A.slots)
    (hm : ∀ q ∈ A.claims i, ρ*rs A.slots (fun k => (r k).event (A.veto i q k)) ≤ 1/1000)
    (hn : ∀ q ∈ A.claims i, 0 ≤ A.value q) :
    rs (A.claims i) A.value*((999/1000)*ρ) ≤ A.credit (fun k => thin ρ (r k)) i := by
  rw [←rs_mul]
  exact rs_mono fun q hq =>
    Rat.mul_le_mul_of_nonneg_left (margin hd hv hp hu hi (hm q hq)) (hn _ hq)

end Offers
end ConstrainedForest.Law
