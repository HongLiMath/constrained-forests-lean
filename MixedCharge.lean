import MixedTops
/-! Four sources cover the inactive weight. Each residual large top is counted once. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (D : PairSolver I) (N : Decomposer (Link I)) (q r : Branch I.n)

theorem inactive_pay (b l a u : Bool) {w : Rat} (hw : 0 ≤ w)
    (hl : l=false) (he : (a && !u) ≠ true) :
    w ≤ w*ind b+(if !b && !l && !a then w else 0)+(if u then w else 0) := by
  subst l
  cases b <;> cases a <;> cases u <;> simp [Rat.le_refl] at * <;> grind

variable {H d M D N q r} {L : Book I.n} {A B : I.Cut} {v : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

namespace Arena
variable (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.firstRows d M)) (hn : ConvexRecovery N)
    (hd : Matching.Edmonds D)
include h hi ht hn hd

theorem inactive_point (hq : q ∈ H.book d) :
    waitingSum (H.mix d M D N q) (H.secondActive d M N) ≤
      H.majorPrice d q*H.residualArity d M (H.largeLinks d M D) q D +
      H.buffered d q+H.firstMissing d M q+(if H.firstUndo d M N q then q.weight else 0) := by
  have hw := Branch_weight_nn h.placed.coarse hq
  have hb : 0 ≤ H.buffered d q := Rat.mul_nonneg hw (ind_nonneg _)
  have hm : 0 ≤ H.firstMissing d M q := by rw [firstMissing]; split <;> first | exact hw | exact Rat.le_refl
  have hu : 0 ≤ (if H.firstUndo d M N q then q.weight else 0) := by
    split <;> first | exact hw | exact Rat.le_refl
  cases hl : H.large d q with
  | true =>
    rw [h.inactive_large hi ht hn hd hq hl]
    exact (show ∀ a b c e : Rat, 0 ≤ b → 0 ≤ c → 0 ≤ e → a ≤ a+b+c+e
      by intros;grind) _ _ _ _ hb hm hu
  | false =>
    rw [majorPrice,if_neg (by simp [hl]),Rat.zero_mul,Rat.zero_add]
    obtain ⟨r,R,hr,he,_⟩ := ((h.mixed_pass hi ht hn hd).atNode q hq).top
      (h.placed.coarse.member q hq).2.1
    have hr' : r ∈ H.mix d M D N q := by rw [hr];exact List.mem_cons_self
    rw [h.inactive_top hi ht hn hd hq hr' he]
    split
    next => exact Rat.add_nonneg (Rat.add_nonneg hb hm) hu
    next hs =>
      have hrq : r=q := by
        rw [mix,combined,if_neg (by simp [hl]),firstFinal,if_neg hs] at hr'
        exact List.mem_singleton.mp hr'
      rw [hrq]
      exact inactive_pay (H.bufferAt d q.p) (H.large d q) (H.firstActive d M q.top)
        (H.firstUndo d M N q) hw hl hs

end Arena
end ConstrainedForest.Instance.TrailSystem
