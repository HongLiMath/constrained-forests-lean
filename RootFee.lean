import FirstRejection
/-! There is at most one root merger, even when prices tie. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n)

def rootPrice := if q.top=H.P then q.p else 0
def firstMissing := if !(H.bufferAt d q.p) && !(H.large d q) && !(H.firstActive d M q.top)
    then q.weight else 0

variable {H d M N q} {L : Book I.n} {A B : I.Cut} {r : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat}

theorem Priced.root_fee (h : H.Priced d) :
    rs (H.book d) (H.rootPrice) ≤ H.peakFee d := by
  by_cases hx : ∃ q ∈ H.book d, q.top=H.P
  · obtain ⟨q,hq,hp⟩ := hx
    rw [rs_single h.coarse.unique hq,rootPrice,if_pos hp]
    · obtain ⟨hs,hl,hu⟩ := h.coarse.member _ hq
      obtain ⟨a,b,ha,hb,he⟩ := hu.attained hl
      rw [← he]
      exact (span_spec _ h.live).2 _ _ (hs _ ha) (hs _ hb)
    · intro r hr hn
      exact if_neg (fun he => hn (h.coarse.top_inj hq hr (he.trans hp.symm)))
  · rw [rs_eq_zero (fun q hq => show H.rootPrice q=0 from
      if_neg (fun he => hx ⟨q,hq,he⟩))]
    exact h.peak_bounds.1

theorem Placed.node_cost_nn (h : H.Placed d y) (hm : H.Ready M) (hc : H.Coarse d L)
    (hq : q ∈ L) : 0 ≤ Strata.cost (H.market d M) q := by
  obtain ⟨hs,hl,hu⟩ := hc.member _ hq
  exact Rat.mul_nonneg (Rat.le_of_lt hu.pos)
    (Rat.add_nonneg (income_nn (h.market_ok hm) hs hl)
      (excess_nn (h.market_ok hm) hs hl.nonempty))

theorem Branch_weight_nn (hc : H.Coarse d L) (hq : q ∈ L) : 0 ≤ q.weight :=
  Rat.mul_nonneg (Rat.natCast_nonneg (a:=q.kids.length)) (Rat.le_of_lt (hc.member _ hq).2.2.pos)
end ConstrainedForest.Instance.TrailSystem
