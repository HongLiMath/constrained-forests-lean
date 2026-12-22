import TradeLimits
/-! A conflict or occupation of the target has a unit charge. Otherwise use the crossing probability of the new links. -/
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

theorem certain (hk : k ∈ A.slots) (q : Branch I.n) (i : α)
    (hr : r ∈ A.used k) (hm : r ∈ q::A.used i) :
    betaAt j*(A.law k).event (A.blocked i q k) ≤
      rs (A.used k) (signal H d M (A.sideAt i q) (q::A.used i)) := by
  apply Rat.le_trans _ (rs_ge (fun v _ => signal_nn h (A.sideAt i q) (q::A.used i) v) hr)
  have ha : (A.law k).event (A.blocked i q k) ≤ 1 :=
    (c.valid _ hk).upper fun _ _ => ind_le _
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ha (Rat.le_of_lt (beta_pos j)))
  rw [Rat.mul_one,signal,decide_eq_true hm,ind_true]
  exact (show ∀ x y : Rat, 4*x≤1 → 0≤y → x ≤ 1+32*y by intros;grind)
    _ _ (beta_small _) (h.source_nonneg _ _)

theorem one_signal (hi : i ∈ A.slots) (hq : q ∈ A.wanted i) (hk : k ∈ A.slots) :
    betaAt j*(A.law k).event (A.blocked i q k) ≤
      rs (A.used k) (signal H d M (A.sideAt i q) (q::A.used i)) := by
  by_cases hn : q ∈ A.used k
  · exact c.certain h hk _ _ hn List.mem_cons_self
  cases he : A.clash i k with
  | true =>
    obtain ⟨r,hr,hm⟩ := clash_iff.mp he
    exact c.certain h hk _ _ hm (List.mem_cons_of_mem _ hr)
  | false =>
    have hx : A.blocked i q k = A.disturbed (A.sideAt i q) k := by
      funext m; simp [blocked,disturbed,he,hn]
    rw [hx]
    apply Rat.le_trans (c.crossing i hi q hq k hk he hn)
    unfold signal supply
    rw [rs_add,rs_smul]
    exact (show ∀ x y : Rat, 0≤x → y ≤ x+y by intros;grind)
      _ _ (rs_nonneg (fun _ _ => ind_nonneg _))

end Measured
end Trades
end ConstrainedForest.Instance.TrailSystem
