import DistanceCut
/-! A residual path between oppositely colored terminals yields a cheap
terminal pair of opposite colors. Induct on the number of available edges
of the path. Shared edges never have to be paid for twice. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

def Bridge (M : I.Edges) (P X : I.Cut) (z : Rat) : Prop :=
  ∃ a b, P a = true ∧ P b = true ∧ X a = true ∧ X b = false ∧ I.Cheap M a b z

theorem bridge_mono {M : I.Edges} {P X : I.Cut} {y z : Rat} (h : I.Bridge M P X y)
    (hy : y ≤ z) : I.Bridge M P X z := by
  obtain ⟨a,b,ha,hb,hx,hy',hw⟩ := h
  exact ⟨a,b,ha,hb,hx,hy',I.cheap_mono hw hy⟩

structure TrailCosts (M : I.Edges) (P : I.Cut) (d : I.Point) (p : I.Coord) (T : Rat) : Prop where
  time : 0 ≤ T
  nonneg : ∀ e, M e = true → 0 ≤ d e
  charge : ∀ e, M e = true → I.price e ≤ d e+p (I.left e)+p (I.right e)
  terminal : ∀ a, P a = true → p a ≤ T
  close : ∀ e, M e = true → ∀ v, v = I.left e ∨ v = I.right e →
    0 < p v → I.NearTerminal M P p T v

theorem last_incident {F : I.Edges} {e : Fin I.m} {v : I.Vertex} (he : F e = true)
    (ha : I.avoid F v e = false) : v = I.left e ∨ v = I.right e := by
  by_cases hl : I.left e = v
  · exact .inl hl.symm
  · by_cases hr : I.right e = v
    · exact .inr hr.symm
    · simp [avoid,he,hl,hr] at ha

namespace TrailCosts
variable {I : Instance} {M : I.Edges} {P : I.Cut} {d : I.Point} {p : I.Coord} {T : Rat}
    (h : I.TrailCosts M P d p T)
include h
theorem directed {e : Fin I.m} (he : M e = true) {v : I.Vertex} (hv : v = I.left e ∨ v = I.right e) :
    I.price e ≤ d e+p (I.other e v)+p v := by
  have := h.charge _ he
  unfold other
  split
  next hl => rw [← hl]; grind
  next hl =>
    have hr := hv.resolve_left (Ne.symm hl)
    rw [hr]
    assumption

theorem walk {a : I.Vertex} {X : I.Cut} (ha : P a = true) (hx : X a = true)
    (k : Nat) {F : I.Edges} {b : I.Vertex}
    (hl : I.Links F a b) (hs : sub F M) (hk : card F ≤ k) :
    I.Bridge M P X (I.priceOf F d+4*T) ∨
      ∃ u, P u = true ∧ X u = true ∧ I.Cheap M u b (I.priceOf F d + 2*T - p b) := by
  induction k generalizing F b with
  | zero =>
    by_cases he : a = b
    · subst b
      have := h.terminal _ ha
      have := h.time
      have := I.price_nonneg (F:=F) (c:=d) (fun e he => h.nonneg _ (hs e he))
      exact .inr ⟨a,ha,hx,I.cheap_refl _ _ (by grind)⟩
    · obtain ⟨e,he,ho,_⟩ := I.last_edge hl he
      have := card_strict (I.avoid_sub F b) he ho
      omega
  | succ k ih =>
    have hn := I.price_nonneg (F:=F) (c:=d) (fun e he => h.nonneg _ (hs e he))
    have ht := h.time
    by_cases he : a = b
    · subst b
      have := h.terminal _ ha
      exact .inr ⟨a,ha,hx,I.cheap_refl _ _ (by grind)⟩
    obtain ⟨e,he,ho,hj,hend⟩ := I.last_edge hl he
    have hh := I.avoid_sub F b
    have hlt := card_strict hh he ho
    have hprice := I.price_with_edge (c:=d) (fun i hi => h.nonneg i (hs i hi)) hh he ho
    have hme := hs e he
    have hd := h.nonneg _ hme
    rcases ih hj (sub_trans hh hs) (by omega) with hb | ⟨u,hu,hc,hcheap⟩
    · exact .inl (I.bridge_mono hb (by grind))
    have he' : I.Cheap M (I.other e b) b (I.price e) := by
      refine ⟨_,point_sub hme,hend,?_⟩
      rw [← I.price_actual,I.point_price]; exact Rat.le_refl
    have hi := I.last_incident he ho
    have := h.directed hme hi
    have hnew : I.Cheap M u b (I.priceOf F d+2*T+p b) :=
      I.cheap_chain hcheap he' (by grind)
    by_cases hp : 0 < p b
    · obtain ⟨v,hv,hcost⟩ := h.close e hme b hi hp
      cases hvx : X v with
      | true => exact .inr ⟨v,hv,hvx,I.cheap_mono hcost (by grind)⟩
      | false =>
        exact .inl ⟨u,v,hu,hv,hc,hvx,I.cheap_chain hnew (I.cheap_sym hcost) (by grind)⟩
    · exact .inr ⟨u,hu,hc,I.cheap_mono hnew (by grind)⟩

theorem bridge {a b : I.Vertex} {X : I.Cut} (ha : P a = true) (hb : P b = true)
    (hx : X a = true) (hy : X b = false) (hl : I.Links M a b) (hp : 0 ≤ p b) :
    I.Bridge M P X (I.dist M d a b + 4*T) := by
  rcases h.walk ha hx I.m (I.route_links h.nonneg hl) I.route_sub (card_le_n _) with
    hh | ⟨u,hu,hxu,hc⟩
  · exact hh
  · have := h.time
    refine ⟨u,b,hu,hb,hxu,hy,I.cheap_mono hc ?_⟩
    unfold dist
    grind

end TrailCosts
end ConstrainedForest.Instance
