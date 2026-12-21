import TreeCandidate
/-! An interior trail can be purchased in the original physical graph.
This argument does not require simplicity, or even distinct physical edges. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet Kruskal Off
variable (I : Instance)

theorem paid_nn (K : I.Cut) (e : Fin I.m) : 0 ≤ I.paid K e := by
  unfold paid
  split
  · exact I.nonneg e
  · exact Rat.le_refl

theorem trail_nn (K : I.Cut) (p : Wire I.n I.m) : 0 ≤ Wire.value (I.paid K) p :=
  rs_nonneg (fun e _ => I.paid_nn K e)

theorem port_some {K : I.Cut} {a b : I.Vertex} (h : I.portNode K a = some b) :
    K a = true ∧ a = b := by
  unfold portNode at h
  split at h
  next he => exact ⟨he,Option.some.inj h⟩
  contradiction

theorem trail_cheap {K P : I.Cut} {y : I.Point} {p : Wire I.n I.m} (hn : I.normal y)
    (ht : Record (I.copyGraph K y) (marked P) p) {a b : I.Vertex}
    (ha : p.src = some a) (hb : p.dst = some b) :
    I.Cheap (I.internalEdges K y) a b (Wire.value (I.paid K) p) := by
  induction ht generalizing a b with
  | init hp =>
    obtain ⟨e,he,rfl⟩ := I.graph_mem hn hp
    obtain ⟨hl,rfl⟩ := I.port_some (a:=I.left e) ha
    obtain ⟨hr,rfl⟩ := I.port_some (a:=I.right e) hb
    have hv : I.internalEdges K y e = true := by
      simp [internalEdges,cap,inner,support,hl,hr,he]
    refine ⟨_,point_sub hv,I.edge_connected (e:=e) (by simp [Proper.singleton]),?_⟩
    rw [← I.price_actual,I.point_price]
    simp only [Wire.value,atom,rs_cons,rs_nil,Rat.add_zero,paid,inner,hl,hr]
    exact Rat.le_refl
  | @flip p _ ih =>
    rw [Wire.rev_value]
    exact I.cheap_sym (ih hb ha)
  | @splice p q _ _ he ho i j =>
    cases hx : p.dst with
    | none => rw [hx] at ho; contradiction
    | some u =>
      obtain ⟨F,hf,hl,hc⟩ := i ha hx
      obtain ⟨G,hg,hr,hd⟩ := j (he.symm.trans hx) hb
      rw [Wire.join_value]
      exact ⟨_,sub_cup hf hg,I.links_join hl hr,
        Rat.le_trans (I.cost_union _ _) (Rat.le_trans (Rat.add_le_add_right.mpr hc) (Rat.add_le_add_left.mpr hd))⟩

theorem internal_edges_sub {K U : I.Cut} (h : sub K U) (y : I.Point) :
    sub (I.internalEdges K y) (I.internalEdges U y) := by
  intro e he
  obtain ⟨h1,h2⟩ := (Bool.and_eq_true _ _).mp he
  exact (Bool.and_eq_true _ _).mpr ⟨I.inner_sub h _ h1,h2⟩

namespace Site.Focus
variable {I : Instance} {w : I.Site} {v : I.Vertex} {b : I.Batch}
  {cut : I.PinCut} {s : SplitOne} {C : I.Chart} {F : I.Edges}
  (h : w.Focus v b) (hm : I.MinPins w.y cut) (hs : Mader s) (hc : (w.space v).Sound C F)
include h hm hs hc
theorem path_bounds {p : Wire I.n I.m} (hp : p ∈ (w.trails v cut s).G) :
    0 ≤ Wire.levelPrice (w.localTerm v) C.d p ∧
    Wire.levelPrice (w.localTerm v) C.d p ≤ Wire.value (I.paid (w.core v cut)) p := by
  have h0 := I.trail_nn (w.core v cut) p
  have hr := h.protected_trails hm hs
  have ht := (w.trails_spec v cut hs).2.traces p hp
  unfold Wire.levelPrice
  cases ha : p.src with
  | none => exact ⟨Rat.le_refl,h0⟩
  | some a =>
    cases hb : p.dst with
    | none => exact ⟨Rat.le_refl,h0⟩
    | some c =>
      by_cases he : a = c
      · subst c
        simp only [bott_self]
        exact ⟨Rat.le_refl,h0⟩
      have hu := hr.complete p hp (by simp [ha,hb,he])
      rw [ha,hb] at hu
      have ha' : w.localTerm v a = true := hu.1
      have hb' : w.localTerm v c = true := hu.2
      have hn : Nonneg (w.localTerm v) C.d := hc.term_nn
      refine ⟨bott_nonneg hn ha' hb',Rat.le_trans (bott_le hn ha' hb') ?_⟩
      obtain ⟨A,hA,hl,hd⟩ := I.trail_cheap h.toGood.normal ht ha hb
      exact hc.cheap (hc.included _ ha') (hc.included _ hb')
        ⟨A,sub_trans hA (I.internal_edges_sub (w.core_spec hm v).inside _),hl,hd⟩

theorem paths_le : (w.trails v cut s).bill C.d id ≤ w.W v cut := by
  rw [← h.trails_cost hs cut]
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt I.copy_pos)
  apply rs_mono
  exact fun _ hp => (h.path_bounds hm hs hc hp).2

theorem price_lower : mst (w.localTerm v) C.d - 6*lambdaCF*root (w.localTerm v) C.d ≤ w.W v cut :=
  Rat.le_trans ((h.protected_trails hm hs).lower_bill hc.term_nn
    (Rat.le_trans (h.trails_upper hs cut) (h.scaled_cap hm))) (h.paths_le hm hs hc)

end Site.Focus
end ConstrainedForest.Instance
