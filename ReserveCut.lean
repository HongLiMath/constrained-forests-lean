import BottleneckWitness
/-! Every nontrivial quotient of a merger of the original book
admits a crossing reserve link at its stated price. -/
set_option autoImplicit false
namespace ConstrainedForest
open Planar Kruskal Strata BSet
variable {n : Nat} {D : Group n} {x a b : Fin n}
theorem Blocks.split_cell (h : D.cell x a ≠ D.cell x b) : D.cell a b = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  apply h
  rw [D.reverse_cell a x,D.reverse_cell b x,D.congr _ _ he]

namespace Instance.TrailSystem
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {q : Branch I.n} {D : Group I.n}

theorem Priced.reserve_crossing (h : H.Priced d) (hq : q ∈ H.book d)
    (hd : ¬ One q.top D) :
    ∃ a b, q.top a = true ∧ q.top b = true ∧ D.cell a b = false ∧ d a b ≤ q.p := by
  obtain ⟨x,y,hx,hy,he⟩ := separated hd
  obtain ⟨hs,_,hr⟩ := h.coarse.member q hq
  have hx' := hs _ hx
  have hy' := hs _ hy
  let X := cap q.top (D.cell x)
  have hn : X x ≠ X y := by simp [X,cap,hx,he,D.refl]
  obtain ⟨a,b,ha,hb,hw,hle⟩ := cut_witness h.nonneg hx' hy' X hn
  have hu := hr.close _ _ hx hy
  have hp := Rat.le_trans hle (Rat.le_trans (H.rounding_cost d (bott_nonneg h.nonneg hx' hy')).1 hu)
  have hv : H.coarseBott d a b ≤ q.p :=
    Rat.le_trans (H.coarse_order' d _ _ (bott_nonneg h.nonneg ha hb)
      (Rat.le_trans (bott_le h.nonneg ha hb) hle)) hu
  have he' : q.top a = q.top b := by
    apply Bool.eq_iff_iff.mpr
    have ht : H.coarseBott d b a ≤ q.p := by
      rw [(H.coarse_ultra d h.nonneg).symm hb ha]
      exact hv
    exact ⟨fun hz => top_closed h.initial q hq _ _ hz hb hv,
      fun hz => top_closed h.initial q hq _ _ hz ha ht⟩
  have ha' : q.top a = true := by
    cases hz : q.top a with
    | true => rfl
    | false =>
      have hz' := he'.symm.trans hz
      simp [X,cap,hz,hz'] at hw
  have hb' := he'.symm.trans ha'
  refine ⟨a,b,ha',hb',Blocks.split_cell (x:=x) ?_,hp⟩
  simpa [X,cap,ha',hb'] using hw

variable (d) (q)
def reserves : List (Link I) :=
  ((allOrdered q.top).filter (fun e =>
    !q.classes.cell e.1 e.2 && decide (d e.1 e.2 ≤ q.p))).map
      (fun e => .reserve e.1 e.2)

variable {d q}
theorem in_reserves {e : Link I} : e ∈ reserves d q ↔
    ∃ a b, e = .reserve a b ∧ q.top a = true ∧ q.top b = true ∧
      q.classes.cell a b = false ∧ d a b ≤ q.p := by
  simp only [reserves,List.mem_map,List.mem_filter,ordered_mem,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hx,hy⟩,rfl⟩
    exact ⟨a,b,rfl,ha,hb,hx,hy⟩
  · rintro ⟨a,b,rfl,ha,hb,hx,hy⟩
    exact ⟨(a,b),⟨⟨ha,hb⟩,hx,hy⟩,rfl⟩
theorem reserve_support (d : Table I.n) (M : Engine I) (q : Branch I.n) :
    (ends M).supported q.top (reserves d q) := by
  intro e he
  obtain ⟨_,_,rfl,ha,hb,_⟩ := in_reserves.mp he
  exact ⟨ha,hb⟩

theorem Priced.reserve_connects (h : H.Priced d) (hq : q ∈ H.book d) (M : Engine I) :
    (ends M).connects q.top q.classes (reserves d q) := by
  intro D hc hd
  obtain ⟨a,b,ha,hb,he,hw⟩ := h.reserve_crossing hq hd
  have hf := Bool.eq_false_iff.mpr (fun ht => Bool.noConfusion (he.symm.trans (hc _ _ ht)))
  exact ⟨.reserve a b,in_reserves.mpr ⟨a,b,rfl,ha,hb,hf,hw⟩,by
    simp [Ends.openEdge,ends,Link.src,Link.dst,he]⟩
end Instance.TrailSystem
end ConstrainedForest
