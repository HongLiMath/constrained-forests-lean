import TradeArithmetic
/-! Generic exchange estimate for a tested candidate with independent rational attempts. -/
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
theorem summed_fee :
    betaAt j*(rs A.slots A.chargeAt-rs A.slots B) ≤ 128*H.Jex d M := by
  have he := rs_mono fun k hk => c.expense k hk
  rw [rs_smul,rs_sub,rs_smul] at he
  have hu := c.uses (H.sourceJ d M L a)
    (fun _ hr => t.prepared.region_j_nn h (ordinary_iff.mp hr).1)
  rw [order_j] at hu
  exact (show ∀ a b x y : Rat, a ≤ 32*b → b ≤ 4*x → x ≤ y → a ≤ 128*y by intros;grind)
    _ _ _ _ he hu (t.prepared.sourceJ_ordinary h)

variable [DecidableEq α]
theorem pencil (hf : H.TrailBound d)
    (ha : let g := A.fix (frequency j)
          Assessed H d C F (oldPart H d M L a S A g) (A.paid g)) :
    rs A.slots (fun i => rs (A.wanted i) Branch.p)*((999/1000)*frequency j) ≤
      H.baseGap d L a S C F+frequency j*rs A.slots A.chargeAt := by
  have hd := (Law.Offers.selected (A:=A.contest) (r:=A.law) c.distinct c.valid
    (freq_pos j) (freq_low j)).1
  exact Law.Offers.selection (A:=A.contest) (r:=A.law) c.distinct c.valid (freq_pos j) (freq_low j)
    (fun _ hi _ hq => c.veto h t hi hq)
    (fun _ hi _ hq => Rat.le_of_lt (t.ord_pos ((c.demands _ hi).incl _ hq)))
    (compare t c.toCorrect hd h.placed.nonneg hf ha)

include hi in
theorem gain (hj : j ∈ levels) (hf : H.TrailBound d)
    (hg : H.baseGap d L a S C F ≤ uPower 35*W)
    (ha : let g := A.fix (frequency j)
          Assessed H d C F (oldPart H d M L a S A g) (A.paid g)) :
    999*rs A.slots (fun i => rs (A.wanted i) Branch.p) ≤
      1000*rs A.slots B+2*(uPower 20*W) :=
  trim_cost hj (Rat.le_of_lt hi.positive) hg (t.prepared.two_prices h hi).2.2.2
    (normalize (freq_eq j) (c.pencil h t hf ha) (c.summed_fee h t))
#print axioms gain

end Measured
end Trades
end ConstrainedForest.Instance.TrailSystem
