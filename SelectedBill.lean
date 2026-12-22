import PhysicalTrial
/-! Charge one base price per selected edge and retain one full
base price per released component. The auxiliary price covers the rest. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal Off BSet FG
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (xs : List (Link I)) (q : Branch I.n) (N : PairSolver I)
def releasedValue := H.largeSum d (fun r => H.gainCount d M (H.largeLinks d M N) r N)
def largeBill := rs (H.largeLinks d M N) (Link.length H d)
variable {H d M xs q N} {A C : I.Cut} {e : Link I} {y : I.Point} {P Q : Position I}

theorem Priced.forest_cost {S : List (Link I)} {Z : List (Position I)}
    (h : H.Priced d) (hq : q ∈ H.book d) (hf : H.LocalForest d M q Z S) :
    rs S (Link.length H d) + q.p*(Z.length:Rat) ≤
      q.tax id + rs S (H.auxFee d q) := by
  have he : rs S (Link.length H d) ≤ rs S (fun e => q.p + H.auxFee d q e) :=
    rs_mono fun i hi => h.allowed_length hq (hf.uses _ hi)
  rw [rs_add S (fun _ => q.p) (H.auxFee d q),rs_const] at he
  exact (show ∀ a m p r z k : Rat, a ≤ m*p+r → m+(z+1)=k →
      a+p*z ≤ (k-1)*p+r by
    intro a m p r z k ha hk
    subst k; grind) _ _ _ _ _ _ he hf.size

theorem recorded_gain (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) (N : PairSolver I) :
    H.majorPrice d q * H.gainCount d M (H.largeLinks d M N) q N =
      q.p * ((H.detachments d M N q).length:Rat) := by
  unfold majorPrice
  split
  · rfl
  next hh => simp [detachments,releases,hh]
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hq : q ∈ H.book d)
    (hn : Matching.Edmonds N) (hb : H.large d q = true)
include h hm hq hn

omit hq in
theorem large_bill :
    H.largeBill d M N + H.releasedValue d M N ≤
      Strata.base (H.book d) + H.selectionPrice d (H.largeSelection d M N) := by
  rw [largeBill,largeLinks,allChosen,rs_flat,releasedValue,largeSum,
    Strata.base,selectionPrice,← rs_add,← rs_add]
  apply rs_mono
  intro r hr
  dsimp only
  rw [recorded_gain]
  exact h.toPriced.forest_cost hr (h.forest_selection hm hr hn)
end Placed
end ConstrainedForest.Instance.TrailSystem
