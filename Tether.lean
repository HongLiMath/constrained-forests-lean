import Transport
/-! Tether loss and the terminal cut condition after splitting. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Off
def posPart (t : Rat) := if 0 ≤ t then t else 0
theorem posPart_bounds (t : Rat) : 0 ≤ posPart t ∧ t ≤ posPart t := by
  unfold posPart; split <;> grind
theorem posPart_le {a b : Rat} (hb : 0 ≤ b) (h : a ≤ b) : posPart a ≤ b := by
  unfold posPart; split <;> grind

theorem tether_arith {l r s : Rat} (hl : 0 < l) (hr : r ≤ 2+12*l)
    (hk : s ≤ r) (hs : 2 ≤ s ∨ r ≤ s) :
    0 ≤ r-s ∧ r-s ≤ posPart (r-2) ∧ posPart (r-2) ≤ 12*l := by
  have := posPart_bounds (r-2)
  exact ⟨by grind,by grind,posPart_le (by grind) (by grind)⟩

namespace Instance
namespace TrailSystem
variable {I : Instance} (H : I.TrailSystem)
structure Protected : Prop where
  complete : Complete H.G (marked H.P)
  pair : ∃ a b, H.P a = true ∧ H.P b = true ∧ a ≠ b
  lower : ∀ X, H.Separates X → 2 ≤ H.degree X

end TrailSystem
namespace Site
variable {I : Instance} (w : I.Site)
def trails (v : I.Vertex) (cut : I.PinCut) (s : SplitOne) : I.TrailSystem :=
  ⟨w.localTerm v,w.core v cut,Off.run s (marked (w.localTerm v)) (I.copyGraph (w.core v cut) w.y)⟩

theorem trails_spec (v : I.Vertex) (cut : I.PinCut) {s : SplitOne} (hs : Mader s) :
    let H := w.trails v cut s
    Complete H.G (marked H.P) ∧ Reduction (I.copyGraph H.K w.y) H.G (marked H.P) :=
  (run_spec hs _ (I.graph_euler _ _)).2

namespace Focus
variable {w : I.Site} {v : I.Vertex} {b : I.Batch} {cut : I.PinCut} {s : SplitOne}
  (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Mader s)
include h hs

theorem trails_cost (cut : I.PinCut) :
    (w.trails v cut s).massCost = w.W v cut := by
  unfold TrailSystem.massCost
  rw [(w.trails_spec v cut hs).2.costs,I.graph_cost h.toGood]
  rfl

theorem trails_length (cut : I.PinCut) :
    (w.trails v cut s).G.length ≤ I.m * (2*I.N^5) :=
  Nat.le_trans (w.trails_spec v cut hs).2.smaller (I.graph_length h.toGood.normal _)

theorem trails_upper (cut : I.PinCut) :
    (w.trails v cut s).r₀ ≤ w.outerCap v cut := by
  have hk := (w.trails_spec v cut hs).2.below (up all)
  have he := Rat.mul_le_mul_of_nonneg_left hk (Rat.le_of_lt I.copy_pos)
  rw [I.graph_out h.toGood] at he
  exact he

include hm

theorem protected_trails : (w.trails v cut s).Protected := by
  let H := w.trails v cut s
  have hr := w.trails_spec v cut hs
  refine ⟨hr.1,h.pair,?_⟩
  rintro X ⟨⟨a,ha,hx⟩,c,hc,hy⟩
  obtain ⟨Y,hne,he⟩ := H.transports hr.2 (a:=some a) (b:=some c) ha hc (X:=X)
    (by simp [up,hx,hy]) h.toGood rfl
  apply Rat.le_trans _ he
  apply h.scaled_split hm
  have hi := outside_ne hne
  cases he' : fromOutside Y a with
  | true => exact ⟨⟨a,ha,he'⟩,c,hc,by grind⟩
  | false => exact ⟨⟨c,hc,by grind⟩,a,ha,he'⟩

theorem trails_lower :
    2 ≤ (w.trails v cut s).r₀ ∨ w.outerCap v cut ≤ (w.trails v cut s).r₀ := by
  let H := w.trails v cut s
  obtain ⟨a,_,ha,_⟩ := h.pair
  obtain ⟨Y,hne,he⟩ := H.transports (w.trails_spec v cut hs).2
    (a:=some a) (b:=none) ha rfl (X:=all) (by simp [up,all]) h.toGood rfl
  by_cases hx : sub (w.localTerm v) (fromOutside Y)
  · exact .inr (Rat.le_trans (enclosing hm hx) he)
  · apply Or.inl
    apply Rat.le_trans _ he
    apply h.scaled_split hm
    refine ⟨⟨a,ha,by simp [fromOutside,hne]⟩,?_⟩
    apply Classical.byContradiction
    intro hz
    apply hx
    intro c hc
    cases hy : fromOutside Y c with
    | false => exact False.elim (hz ⟨c,hc,hy⟩)
    | true => rfl

theorem tether :
    let r := w.outerCap v cut
    let s₀ := (w.trails v cut s).r₀
    0 ≤ r-s₀ ∧ r-s₀ ≤ posPart (r-2) ∧ posPart (r-2) ≤ 12*lambdaCF :=
  tether_arith lambda_pos (h.scaled_cap hm) (h.trails_upper hs cut) (h.trails_lower hm hs)

end Focus
end Site
end Instance
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Focus.tether
