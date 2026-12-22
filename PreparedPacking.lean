import SourceInput
/-! Every source has a polynomial-size explicit tree distribution. At binary sources the choice is proportional. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h

theorem ordinary_mass (hq : q ∈ H.sourceBook L a) (ha : sourceFlag L a q.top=true) :
    0 < rs (H.localList d M q) (Link.rate H) ∧
      gap (rs (H.localList d M q) (Link.rate H)) 1 ≤ ξ := by
  obtain ⟨hm,hv⟩ := g.active hq ha
  obtain ⟨hs,hl,_⟩ := g.plan.legal hq
  have hh := binary_load (h.placed.market_ok h.ready) hs hl (g.source_binary hq ha)
    (g.ordinary.top _ hm hv) (g.ordinary.children _ hm hv)
  rw [H.local_load]
  have ht : ξ < 1 := (show ∀ x : Rat, 100*x ≤ 1 → x < 1 by intros;grind) _ xi_bound
  exact ⟨(binary_rate (Rat.le_of_lt xi_pos) ht hh.1).1,hh.2.2⟩

include hi hn
theorem source_packed (hq : q ∈ H.sourceBook L a) :
    (ends M).Packed q.top q.classes (H.localList d M q) (H.scaledRate sourceSlack)
      (H.sourceLaw d M L a N q) := by
  obtain ⟨hs,hl,_⟩ := g.plan.legal hq
  have hz := Rat.le_of_lt slack_bounds.2.1
  have hz' := slack_bounds.2.2.2.2.2.2
  have ht := g.source_top h hi hq
  rw [sourceLaw]
  split
  next ha =>
    obtain ⟨hm,hv⟩ := g.active hq ha
    exact h.placed.binary_packing h.ready hl hs (g.source_binary hq ha) hz hz' ht
      (g.plan.start.children _ hm hv)
  next => exact h.placed.packing h.ready hl hs hn hz hz' ht

theorem source_capacity (hq : q ∈ H.sourceBook L a) :
    Capacity (H.localList d M q) (fun e => (1+sourceSlack)*e.rate H)
      (H.sourceLaw d M L a N q) := by
  apply (g.source_packed h hi hn hq).loads.mono
  exact fun _ he => Rat.mul_le_mul_of_nonneg_right
    (lift_value (Rat.le_of_lt slack_bounds.2.1) slack_bounds.2.2.2.2.2.2).2.2.2
    (h.placed.local_nn h.ready q _ he)

theorem source_ticket (hq : q ∈ H.sourceBook L a) :
    H.Tickets d M q sourceSlack (H.draws d M L a N q) := by
  have hh := g.source_packed h hi hn hq
  exact plain_tickets (g.plan.legal hq).2.1 hh.valid hh.trees (g.source_capacity h hi hn hq)

end Prepared
end ConstrainedForest.Instance.TrailSystem
