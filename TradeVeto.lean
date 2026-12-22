import TradeSignal
/-! The total veto probability is below one part in a thousand even with the owner's own charge included. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

open Sampled
namespace Measured
variable {B : α → Rat} (c : Measured H d M L a S A j B) (h : H.Arena d M s)
    (t : H.Sampled d M L a W S) (hi : H.InitialBounds d M s W C F T)
include c h

include t
omit c h in
theorem seen {Q : Book I.n} (hs : Q.length≤4) :
    rs (H.ordList L a) (fun r => ind (decide (r ∈ Q))) ≤ 4 := by
  have hs' : InSet Q ((H.ordList L a).filter (fun r => decide (r ∈ Q))) :=
    fun _ hh => of_decide_eq_true (List.mem_filter.mp hh).2
  have hh := rs_included (t.ord_distinct.filter _) hs' (f:=fun _ => (1:Rat))
    (fun _ _ => (by decide +kernel : (0:Rat) ≤ 1))
  rw [rs_const,rs_const,Rat.mul_one,Rat.mul_one] at hh
  rw [rs_ind]
  exact Rat.le_trans hh (Rat.natCast_le_natCast.mpr hs)

theorem sum_signal (hu : i ∈ A.slots) (hq : q ∈ A.wanted i) :
    rs (H.ordList L a) (signal H d M (A.sideAt i q) (q::A.used i)) ≤ 164 := by
  have hm := rs_included t.ord_distinct
    (show InSet (H.sourceBook L a) (H.ordList L a) from fun _ hv => (ordinary_iff.mp hv).1)
    (f:=fun r => H.sourceCut d M r (A.sideAt i q)) (fun _ _ => h.source_nonneg _ _)
  have ht := Rat.le_trans hm (Rat.le_trans (t.total_sources h _) (c.degree _ hu _ hq))
  have hs : (q::A.used i).length ≤ 4 := Nat.succ_le_succ (c.few _ hu)
  unfold signal
  rw [rs_add,rs_smul]
  exact (show ∀ x y : Rat, x≤4 → y≤5 → x+32*y≤164 by intros;grind)
    _ _ (seen t hs) ht

theorem veto (hu : i ∈ A.slots) (hq : q ∈ A.wanted i) :
    frequency j*rs A.slots (fun k => (A.law k).event (A.blocked i q k)) ≤ 1/1000 := by
  have he := rs_mono (fun k hk => c.one_signal h hu hq (k:=k) hk)
  rw [rs_smul] at he
  have hh := Rat.le_trans he (c.uses _ (fun _ _ => signal_nn h _ _ _))
  rw [←freq_eq j,Rat.mul_assoc] at hh
  exact (show ∀ x y : Rat, 1000000*x ≤ 4*y → y≤164 → x ≤ 1/1000 by intros;grind)
    _ _ hh (c.sum_signal h t hu hq)

end Measured
end Trades
end ConstrainedForest.Instance.TrailSystem
