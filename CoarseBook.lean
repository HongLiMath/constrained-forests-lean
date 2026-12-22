import JumpAccount
/-! The concrete hierarchy. Root and table quantities are expressed
using exactly the split graph and the fractional links. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding Off BSet Strata

def Strata.base {n : Nat} (L : Book n) := rs L (fun q => q.tax id)

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
def book := hierarchy H.P (H.coarseBott d)
def peakFee := Strata.span H.P (H.coarseBott d)
abbrev Coarse (L : Book I.n) := Strata.History (H.coarseBott d) H.P L
def zCost := linkCost (H.weightedDist d) (H.outerLinks d M)
def zPremium := linkCost (fun a b => premium (H.prices d) (H.coarseBott d a b)) (H.outerLinks d M)
def initError := rs (H.book d) (Strata.cost (H.market d M))
def rootError := H.bar d M H.P - 2

theorem market_excess (A : I.Cut) :
    Strata.excess (H.market d M) A = H.bar d M A - 2 := by
  rw [Strata.excess,Strata.degree,H.market_cut]

theorem diag_coarse (a : I.Vertex) : H.coarseBott d a a = 0 := by
  rw [coarseBott,bott_self,H.coarse_zero']
theorem r_nonneg : 0 ≤ H.r₀ :=
  Rat.mul_nonneg (Rat.le_of_lt I.copy_pos) (rs_nonneg (fun _ _ => ind_nonneg _))

theorem market_quote : Strata.quote (H.market d M) (H.coarseBott d) (premium (H.prices d)) =
    H.bill d (H.allFees d) + H.zPremium d M := by
  rw [Strata.quote,H.market_sum]
  have he : ∀ p : Trail I, premium (H.prices d) (pairFee (H.coarseBott d) p.src p.dst) =
      H.allFees d (Wire.levelPrice H.P d p) := by
    rintro ⟨(_|a),(_|b),es⟩ <;>
      simp only [Wire.levelPrice,pairFee,H.allFees_zero,(H.grid_prices d).premium_zero] <;> rfl
  simp only [he]
  simp only [pairFee,(H.grid_prices d).premium_zero,Rat.mul_zero,Rat.zero_add]
  rfl

variable {H d M} {y : I.Point} {L : Book I.n} {q : Branch I.n}

theorem Protected.live (h : H.Protected) : Live H.P := by
  obtain ⟨a,_,ha,_⟩ := h.pair
  exact ⟨a,ha⟩

namespace Priced
variable (h : H.Priced d)
include h

theorem initial : Initial (H.coarseBott d) H.P (H.book d) :=
  hierarchy_spec (H.coarse_ultra d h.nonneg) h.live
theorem coarse : H.Coarse d (H.book d) := initial_history h.initial
theorem peak_bounds : 0 ≤ H.peakFee d ∧ H.peakFee d ≤ 2*root H.P d := by
  obtain ⟨a,b,ha,hb,he⟩ := (span_spec (H.coarseBott d) h.live).1
  rw [peakFee,← he]
  exact ⟨(H.coarse_ultra d h.nonneg).nn _ _ ha hb,
    Rat.le_trans (H.rounded_twice d (bott_nonneg h.nonneg ha hb))
      (Rat.mul_le_mul_of_nonneg_left (bott_root h.nonneg ha hb) (by decide +kernel))⟩

theorem branch_price (hc : H.Coarse d L) (hq : q ∈ L) : q.p ∈ H.prices d := by
  obtain ⟨hs,hl,hr⟩ := hc.member _ hq
  obtain ⟨a,b,ha,hb,he⟩ := hr.attained hl
  exact price_iff.mpr ⟨a,b,hs _ ha,hs _ hb,coarse_pos_inv h.nonneg (hs _ ha) (hs _ hb)
    (by rw [he]; exact hr.pos),he⟩

theorem coarse_base (hc : H.Coarse d L) :
    base L = rs (run H.P d) (fun q => H.rounded d q.p) :=
  reprice_sum h.nonneg (H.coarse_order' d) (H.coarse_zero' d) hc id rfl

theorem coarse_premium (hc : H.Coarse d L) :
    rs L (fun q => q.tax (premium (H.prices d))) = rs (run H.P d) (fun q => H.allFees d q.p) :=
  reprice_sum h.nonneg (H.coarse_order' d) (H.coarse_zero' d) hc _ (H.grid_prices d).premium_zero
end Priced

namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem z_bounds : 0 ≤ H.zPremium d M ∧ H.zPremium d M ≤ H.zCost d M ∧
    H.zCost d M ≤ 1000000 * networkCost I (H.exterior d) := by
  have hw : legal H.P (H.outerLinks d M) := (h.outer_table hm).valid
  refine ⟨hw.cost (fun _ _ ha hb =>
    ((H.grid_prices d).premium_bounds ((H.coarse_ultra d h.nonneg).nn _ _ ha hb)).1),
    ?_,(h.outer_table hm).cost⟩
  apply rs_mono
  intro e he
  obtain ⟨ha,hb,hc⟩ := hw e he
  exact Rat.mul_le_mul_of_nonneg_left ((show ∀ x y : Rat, 0 ≤ x → y ≤ x+y by
    intros; grind) _ _ (h.nonneg _ _ ha hb)) hc

theorem root_eq : H.bar d M H.P = H.r₀ + H.extra := by
  have hw : legal H.P (H.outerLinks d M) := (h.outer_table hm).valid
  have ht : loadOn (H.outerLinks d M) H.P = 0 := by
    apply rs_eq_zero
    intro e he
    obtain ⟨ha,hb,_⟩ := hw e he
    simp [ha,hb]
  rw [bar,ht,Rat.add_zero,augmented,hm.root,ind_true,Rat.one_mul,
    H.degree_agree h.complete (Y:=all) (fun _ he => he)]
  rfl

theorem root_error (hr : H.r₀ ≤ 2+12*lambdaCF) :
    0 ≤ H.rootError d M ∧ H.rootError d M ≤ 12*lambdaCF := by
  rw [rootError,h.root_eq hm,extra]
  exact (show ∀ r l : Rat, 0 < l → r ≤ 2+12*l →
    0 ≤ r + posPart (2-r) - 2 ∧ r + posPart (2-r) - 2 ≤ 12*l by
    unfold posPart; intros; split <;> grind) _ _ lambda_pos hr
end Placed
end Instance.TrailSystem
end ConstrainedForest
