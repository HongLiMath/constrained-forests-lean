import SelectedEntries
/-! A positive linear sum at the prices of the large regular mergers. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Strata Kruskal
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (f g : Branch I.n → Rat)
def largeSum := rs (H.book d) (fun q => H.majorPrice d q*f q)
theorem largeSum_add : H.largeSum d (fun q => f q + g q) = H.largeSum d f + H.largeSum d g := by
  simp only [largeSum,Rat.mul_add,rs_add]
theorem largeSum_mul (a : Rat) :
    H.largeSum d (fun q => a*f q) = a*H.largeSum d f := by
  rw [largeSum,largeSum,← rs_smul]
  apply rs_congr
  intro q _
  dsimp only
  exact (show ∀ a b c : Rat, a*(b*c) = b*(a*c) by intros; grind) _ _ _
theorem largeSum_unit : H.largeSum d (fun _ => 1) = H.bigCount d := by
  simp [largeSum,bigCount]

variable {H d f g M} {y : I.Point} {s : I.Site} {W C F T : Rat} {S : Choice I}
namespace Priced
variable (h : H.Priced d)
include h
theorem large_mono (he : ∀ q ∈ H.book d, H.large d q = true → f q ≤ g q) :
    H.largeSum d f ≤ H.largeSum d g := by
  apply rs_mono
  intro q hq
  cases hb : H.large d q with
  | true => exact Rat.mul_le_mul_of_nonneg_left (he _ hq hb) (h.major_nn hq)
  | false => simp [majorPrice,hb,Rat.le_refl]

theorem restrict_large (hf : Nonnegative (H.book d) f) :
    H.largeSum d f ≤ rs (H.book d) (fun q => q.p*f q) := by
  apply rs_mono
  intro q hq
  apply Rat.mul_le_mul_of_nonneg_right _ (hf q hq)
  rw [majorPrice]; split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (h.coarse.member q hq).2.2.pos

theorem large_dear (M : Engine I) :
    H.largeSum d (H.dearCount d M) ≤ H.dearNumber d M :=
  h.restrict_large (fun _ _ => rs_nonneg fun _ _ => ind_nonneg _)
end Priced

theorem Placed.large_income (h : H.Placed d y) (hm : H.Ready M) :
    H.largeSum d (income (H.market d M)) ≤ H.initError d M := by
  have hg := h.market_ok hm
  apply Rat.le_trans (h.restrict_large ?_)
  · exact rs_mono fun _ hq => (excess_component h.coarse hg hq).2.2.1
  · intro q hq
    obtain ⟨hs,hl,_⟩ := h.coarse.member _ hq
    exact income_nn hg hs hl

theorem Arena.occupation_budget (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hs : H.Acceptable d M S) :
    H.largeSum d (occupied (H.allChosen d S)) ≤ 10*ν*W :=
  (show ∀ u a m b v w : Rat, u ≤ a+m → a ≤ 3*b*w → m ≤ 4*v*w → 100*b ≤ v →
      0 < b → 0 < w → u ≤ 10*v*w by
    intro u a m b v w hu ha hm hv hb hw
    have := Rat.mul_nonneg (Rat.le_of_lt hb) (Rat.le_of_lt hw)
    have := Rat.mul_le_mul_of_nonneg_right hv (Rat.le_of_lt hw)
    grind) _ _ _ _ _ _ (hs.occupation h.placed.toPriced) (hi.count_bound h.placed.toPriced)
      (h.selection_budget hi hs) bOne_small bOne_pos hi.positive
end ConstrainedForest.Instance.TrailSystem
