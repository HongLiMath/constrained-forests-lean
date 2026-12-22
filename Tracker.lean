import CoreTables
/-! The unit links in the tracking table only witness a split short pair.
Only the restricted links enter the restricted purchase budget. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal BSet
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {j : Key I} {M : Engine I}
    {X : I.Cut}

theorem units_valid : legal (H.sites d j) (H.units d j) := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨ha,hb,_⟩ := quick_iff.mp hp
  exact ⟨ha,hb,(by decide +kernel : (0:Rat) ≤ 1)⟩
theorem unit_detect (hx : loadOn (H.units d j) X < 1) : H.steady d j X = true := by
  rw [steady,List.all_eq_true]
  intro p hp
  have he : Leg.mk p.1 p.2 1 ∈ H.units d j := List.mem_map.mpr ⟨p,hp,rfl⟩
  have hh := rs_ge (xs:=H.units d j) (f:=fun e => ind (X e.x != X e.y)*e.len)
    (fun _ h => Rat.mul_nonneg (ind_nonneg _) (units_valid _ h).2.2) he
  have ht : ind (X p.1 != X p.2)*1 < 1 := le_lt hh hx
  cases hx : X p.1 <;> cases hy : X p.2 <;> try rfl
  all_goals rw [hx,hy] at ht; exact False.elim ((by decide +kernel : ¬((1:Rat)*1 < 1)) ht)

namespace Placed
variable {y : I.Point} (h : H.Placed d y) (hm : H.Ready M) (hj : j ∈ H.groups d)
include h hm
theorem bar_load (X : I.Cut) : 0 ≤ loadOn (H.outerLinks d M) X :=
  (h.outer_table hm).valid.load X
theorem bar_small (hs : sub X H.P) (hn : ∃ i, X i = true)
    (hx : H.bar d M X ≤ 11/5) : X ∈ H.smallCuts M := by
  apply (h.in_small hm).mpr
  exact ⟨hs,hn,(show ∀ u v : Rat, 0 ≤ v → u+v ≤ 11/5 → u ≤ 11/5 by
    intros; grind) _ _ (h.bar_load hm X) hx⟩
theorem bar_excess (hs : sub X H.P) (hn : ∃ i, X i = true) :
    loadOn (H.outerLinks d M) X ≤ H.bar d M X - 2 := by
  obtain ⟨i,hi⟩ := hn
  have ht := H.aug_lower h.toProtected hm.root ⟨i,hs _ hi,hi⟩
  exact (show ∀ a b : Rat, 2 ≤ a → b ≤ a+b-2 by intros; grind) _ _ ht
theorem exterior_cover (hx : X ∈ H.smallCuts M) :
    M.need H.P (H.exterior d) X ≤ loadOn (H.outerLinks d M) X := (h.outer_table hm).cover X hx
include hj
theorem full_cost :
    linkCost d (H.fullLinks d M j) ≤ 1000000*(H.inCost d j+H.outCost d j) := by
  rw [← h.core_price j]
  exact (h.full_table hm hj).cost
theorem cheap_cost :
    linkCost d (H.cheapLinks d M j) ≤ 2000000*H.outCost d j := by
  have ht := (h.cheap_table hm hj).cost
  rw [cheap_price,← Rat.mul_assoc,show (1000000:Rat)*2=2000000 by decide +kernel] at ht
  exact ht
theorem track_valid : legal (H.sites d j) (H.tracker d M j) :=
  (h.cheap_table hm hj).valid.add units_valid
theorem track_detect (hx : loadOn (H.tracker d M j) X < 1) : H.steady d j X = true := by
  rw [tracker,load_add] at hx
  exact unit_detect ((show ∀ u v : Rat, 0 ≤ u → u+v < 1 → v < 1 by intros; grind)
    _ _ ((h.cheap_table hm hj).valid.load X) hx)
theorem track_cover (hc : X ∈ H.smallCuts M) (hx : loadOn (H.tracker d M j) X < 1) :
    M.need (H.sites d j) (H.coreNetwork d j) X ≤ loadOn (H.cheapLinks d M j) X :=
  (h.cheap_table hm hj).cover _ (List.mem_filter.mpr ⟨hc,h.track_detect hm hj hx⟩)
end Placed
end ConstrainedForest.Instance.TrailSystem
