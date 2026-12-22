import SlotWeight
/-! Proportional realization of a heavy pair and a pointwise bound on the amount reserved on each link. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)} 

structure Supply (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (q : Branch I.n)
    (t : Rat) (G : FG.Graph I.Cut) : Prop where
  legal : q.Legal
  positive : 0 < t
  rates : Nonnegative (H.localList d M q) (Link.rate H)
  ticket : ∀ i ∈ H.localList d M q, q.p ≤ i.ticket H d
  slot : ∀ A B, Adj G A B → A ∈ q.kids ∧ B ∈ q.kids ∧ A ≠ B ∧ t ≤ H.slotTotal d M q (A,B)

theorem Placed.supply (h : H.Placed d y) (hm : H.Ready M)
    (hc : H.Coarse d L) (hq : q ∈ L) (ht : 0 < t) :
    H.Supply d M q t (H.localGraph d M q t) := by
  have hl := (hc.member _ hq).2.1
  refine ⟨hl,ht,h.local_rate_nn hm _,?_,?_⟩
  · intro i hi
    rw [← (local_fee (e:=i) hc hq (List.mem_filter.mp hi).2).1]
    exact i.ticket_ge H d
  · intro A B he
    have hs := h.pair_matrix hm q.kids
    obtain ⟨ha,hb,hn,_⟩ := hs.heavy_iff.mp he
    exact ⟨ha,hb,hn,slot_lower hl he hs⟩

namespace Supply
variable (u : H.Supply d M q t G)
include u
theorem nn (v : FG.Edge I.Cut) : Nonnegative (H.localList d M q) (H.slotEntry v) :=
  fun _ he => Rat.mul_nonneg (u.rates _ he) (ind_nonneg _)
theorem total (hv : Adj G v.1 v.2) : 0 < H.slotTotal d M q v :=
  lt_le u.positive (u.slot _ _ hv).2.2.2
theorem valid (hv : Adj G v.1 v.2) : (H.slotLaw d M q v).Valid :=
  Law.proportional_valid (u.nn _) (u.total hv)
theorem rate_cap (hv : Adj G v.1 v.2) (he : e ∈ H.localList d M q) :
    0 ≤ H.slotRate d M q v e ∧ t*H.slotRate d M q v e ≤ e.rate H := by
  have hn := Rat.mul_nonneg (Rat.le_of_lt (inv_pos (u.total hv))) (u.nn v e he)
  refine ⟨hn,Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (u.slot _ _ hv).2.2.2 hn) ?_⟩
  change H.slotTotal d M q v * H.slotRate d M q v e ≤ e.rate H
  rw [slotRate,← Rat.mul_assoc,Rat.mul_comm (H.slotTotal d M q v),inv_right (u.total hv),
    Rat.one_mul]
  simpa [slotEntry] using Rat.mul_le_mul_of_nonneg_left (ind_le (fitsSlot v e)) (u.rates _ he)

theorem mean (v : FG.Edge I.Cut) (f : Link I → Rat) :
    (H.slotLaw d M q v).mean f=rs (H.localList d M q) (fun i => H.slotRate d M q v i*f i) := by
  rw [slotLaw,Law.proportional_mean (u.nn _)]
  simp only [slotRate,Rat.mul_assoc,rs_smul,slotTotal]
end Supply
end ConstrainedForest.Instance.TrailSystem
