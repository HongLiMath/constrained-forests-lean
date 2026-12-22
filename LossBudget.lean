import ChildLoss
/-! Loss budget and the prohibition of bad cheap links. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata Kruskal
theorem bOne_sparse : bOne ≤ sparseRate :=
  hp_anti (by decide +kernel : 100*(220000+1440)*196 ≤ R₀)
theorem cheap_strict {p : Rat} (hp : 0 < p) : ν*p < p := by
  exact (show ∀ x p : Rat, 100*x ≤ 1 → 0 < p → x*p < p by
    intro x p he hh
    have := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt hh)
    grind) _ _ nu_small hp

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {s : I.Site} {W C F T : Rat} {q : Branch I.n} {e : Link I} {y : I.Point}

theorem Placed.loss_bound (h : H.Placed d y) (hm : H.Ready M) :
    H.bigLoss d M ≤ H.bigDegree d M + 2*H.dearCapacity d M := by
  rw [bigDegree,dearCapacity,← rs_smul,← rs_add]
  apply rs_mono
  intro q hq
  rw [H.kids_loss d M (h.coarse.member _ hq).2.1]
  have he : 0 ≤ H.dearMass d M q := rs_nonneg fun _ hi =>
    Rat.mul_nonneg (h.local_rate_nn hm q _ hi) (ind_nonneg _)
  have ht : H.majorPrice d q ≤ q.p := by
    rw [majorPrice]; split
    · exact Rat.le_refl
    · exact Rat.le_of_lt (h.coarse.member _ hq).2.2.pos
  exact (show ∀ a b c e : Rat, a ≤ b → 0 ≤ e → a*(c+2*e) ≤ a*c+2*(b*e) by
    intro a b c e hh hn; have := Rat.mul_le_mul_of_nonneg_right hh hn; grind) _ _ _ _ ht he

theorem Arena.loss_budget (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) :
    H.bigLoss d M ≤ 27*sparseRate*W :=
  (show ∀ x d c w b a : Rat, x ≤ d+2*c → d ≤ 7*b*w → c ≤ 10*a*w →
      b ≤ a → 0 < w → x ≤ 27*a*w by
    intro x d c w b a he hd hc hb hw
    have := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt hw); grind) _ _ _ _ _ _
    (h.placed.loss_bound h.ready) (h.aux_budget hi).1 (h.dear_budget hi).1 bOne_sparse hi.positive

namespace Priced
variable (h : H.Priced d) (hq : q ∈ H.book d)
include h hq
theorem cheap_ordinary (he : H.cheap d q e = true) : e.backup = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  have hp := (h.coarse.member q hq).2.2.pos
  have ht := le_lt (of_decide_eq_true he) (cheap_strict hp)
  rw [auxFee,if_pos hh] at ht
  exact (show ∀ p : Rat, 0 < p → 2*p < p → False by intros; grind) _ hp ht

theorem cheap_compatible (hb : H.large d q = true) (he : H.cheap d q e = true) :
    badEdge I q e.src e.dst = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  have hp := (h.coarse.member q hq).2.2.pos
  have ht := le_lt (of_decide_eq_true he) (cheap_strict hp)
  simp only [auxFee,h.cheap_ordinary hq he,Bool.false_eq_true,↓reduceIte,
    conflictFee,majorPrice,hb,hh,ind_true,Rat.mul_one] at ht
  exact (show ∀ a b p : Rat, 0 ≤ a → 0 ≤ b → a+b+p < p → False by intros; grind)
    _ _ _ (e.premium_nn H d) (h.entryFee_nn e) ht

theorem allowed_length (he : e ∈ H.allowed d M q) :
    e.length H d ≤ q.p+H.auxFee d q e := by
  obtain ⟨ht,hb⟩ := h.aug_local hq (h.allowed_sub hq e he)
  cases hr : e.backup with
  | true =>
    exact (show ∀ x y z : Rat, x ≤ y → 0 ≤ z → x ≤ y+z by intros; grind)
      _ _ _ (hb hr) (h.aux_nn hq e)
  | false =>
    have hw := e.length_bound H d
    rw [Link.ticket,(local_fee h.coarse hq ht).1] at hw
    simp only [auxFee,hr,Bool.false_eq_true,↓reduceIte]
    exact (show ∀ x p a b c : Rat, x ≤ p+a → 0 ≤ b → 0 ≤ c → x ≤ p+(a+b+c)
      by intros; grind) _ _ _ _ _ hw (h.entryFee_nn e) (h.conflict_nn hq e)
end Priced
end Instance.TrailSystem
end ConstrainedForest
