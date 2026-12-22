import LinkFacts
/-! The exterior, full and restricted tables on the actual subdivided
networks. A trace is constant on the classes iff it respects every short pair. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Kruskal Planar
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (j : Key I)
def outerLinks := M.buy H.P (H.exterior d) (H.weightedDist d) (H.smallCuts M)
def fullLinks := M.buy (H.sites d j) (H.coreNetwork d j) d (H.smallCuts M)
def quickPairs := (Trace.columns (H.sites d j)).filter fun p =>
  decide (d p.1 p.2 ≤ 10*H.ownerPrice d j)
def steady (X : I.Cut) := (H.quickPairs d j).all (fun p => X p.1 == X p.2)
def retainedCuts := (H.smallCuts M).filter (H.steady d j)
def cheapLinks := M.buy (H.sites d j) (H.coreNetwork d j) d (H.retainedCuts d M j)
def units : ConstrainedForest.Links I.n := (H.quickPairs d j).map fun p => ⟨p.1,p.2,1⟩
def tracker := H.cheapLinks d M j ++ H.units d j
def bar (X : I.Cut) := H.augmented M.root X + loadOn (H.outerLinks d M) X

variable {H d M j} {X : I.Cut} {p : Key I}
theorem quick_iff : p ∈ H.quickPairs d j ↔ H.sites d j p.1 = true ∧
    H.sites d j p.2 = true ∧ d p.1 p.2 ≤ 10*H.ownerPrice d j := by
  simp only [quickPairs,List.mem_filter,Trace.in_columns,decide_eq_true_eq,and_assoc]
theorem steady_iff : H.steady d j X = true ↔
    ∀ a b, H.sites d j a = true → H.sites d j b = true →
      d a b ≤ 10*H.ownerPrice d j → X a = X b := by
  rw [steady,List.all_eq_true]
  constructor
  · exact fun h a b ha hb hl => eq_of_beq (h (a,b) (quick_iff.mpr ⟨ha,hb,hl⟩))
  · intro h p hp
    obtain ⟨ha,hb,hl⟩ := quick_iff.mp hp
    exact beq_iff_eq.mpr (h _ _ ha hb hl)
theorem same_hits (Y : BSet (Pin I)) :
    Trace.hits (H.cheapNetwork d j) Y = Trace.hits (H.coreNetwork d j) Y := by
  have hh : ∀ A B : Lines I, Trace.hits (A ++ B) Y = Trace.hits A Y + Trace.hits B Y :=
    fun _ _ => rs_append _ _ _
  rw [cheapNetwork,coreNetwork,hh,hh,Trace.inflate_hits,Trace.inflate_hits]

namespace Placed
variable {y : I.Point} (h : H.Placed d y) (hm : H.Ready M) (hj : j ∈ H.groups d)
include h hj
theorem has_site : ∃ a, H.sites d j a = true :=
  ⟨j.1,sites_iff.mpr ⟨j,group_start hj,h.refl (group_key hj),Or.inl rfl⟩⟩
include hm
omit hj in
theorem outer_table :
    M.Paid H.P (H.exterior d) (H.weightedDist d) (H.smallCuts M) (H.exterior d) :=
  Engine.pay (hm.solve.unrestricted site_inj ⟨_,hm.root⟩ (h.cut_tree hm) (sub_refl _)
    h.weighted_metric h.exterior_domination)
theorem full_table :
    M.Paid (H.sites d j) (H.coreNetwork d j) d (H.smallCuts M) (H.coreNetwork d j) :=
  Engine.pay (hm.solve.unrestricted site_inj (h.has_site hj) (h.cut_tree hm) (h.sites_sub j)
    (h.terminal_metric.restrict (h.sites_sub j)) (h.core_domination hj))
theorem cheap_table :
    M.Paid (H.sites d j) (H.coreNetwork d j) d (H.retainedCuts d M j) (H.cheapNetwork d j) :=
  Engine.pay (hm.solve.restricted site_inj (h.has_site hj)
    ((h.cut_tree hm).filter (H.steady d j)) (h.sites_sub j)
    (h.terminal_metric.restrict (h.sites_sub j))
    (fun _ hx => steady_iff.mp (List.mem_filter.mp hx).2) same_hits
    (fun _ hu => h.cheap_domination hj hu))
end Placed
end ConstrainedForest.Instance.TrailSystem
#print axioms ConstrainedForest.Instance.TrailSystem.Placed.cheap_table
