import HeightCut
/-! Discrete strip decomposition by signatures on all good horizontal
intervals. A gap with no terminal need not itself become a subproblem. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
theorem map_same {α β : Type} {xs : List α} {f g : α → β} :
    xs.map f = xs.map g ↔ ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.cons.injEq,ih,List.mem_cons]
    grind

namespace Instance.Site
variable {I : Instance} (w : I.Site)
def goodLevel (d : Slice) : Bool := decide (d.x < w.diam) && decide (w.horLoss w.hor d.x ≤ lambdaCF)
def cuts := w.grid.filter w.goodLevel
def high (d : Slice) := above w.hor d.x
def zones : I.Partition := Blocks.byLabel (fun u => w.cuts.map (fun d => w.high d u))
def strip (v : I.Vertex) := cap w.kept (w.zones.fiber v)
def used := w.zones.onto w.P
def lowSide (u : I.Vertex) : I.Cut :=
  fun v => w.cuts.any (fun d => w.high d u && !(w.high d v))
def highSide (u : I.Vertex) : I.Cut :=
  fun v => w.cuts.any (fun d => !(w.high d u) && w.high d v)
def retained (u : I.Vertex) := w.strip (w.zones.rep u)

theorem cut_spec {d : Slice} :
    d ∈ w.cuts ↔ d ∈ w.grid ∧ d.x < w.diam ∧ w.horLoss w.hor d.x ≤ lambdaCF := by
  simp [cuts,goodLevel]
theorem cut_pos {d : Slice} (hd : d ∈ w.cuts) : 0 < d.x :=
  (w.grid_part.valid d (w.cut_spec.mp hd).1).2.1
theorem zones_spec {u v : I.Vertex} :
    w.zones.cell u v = true ↔ ∀ d ∈ w.cuts, w.high d u = w.high d v := by
  simp only [zones,Blocks.byLabel,decide_eq_true_eq,map_same]

theorem strip_iff {v u : I.Vertex} : w.strip v u = true ↔ w.kept u = true ∧ w.zones.rep u = v := by
  simp only [strip,cap,Bool.and_eq_true,w.zones.fiber_mem]
theorem retained_iff {u v : I.Vertex} :
    w.retained u v = true ↔ w.kept v = true ∧ ∀ d ∈ w.cuts, w.high d u = w.high d v := by
  rw [retained,w.strip_iff,← w.zones_spec,← w.zones.rep_eq]
  exact and_congr_right (fun _ => eq_comm)

theorem strip_kept (v : I.Vertex) : sub (w.strip v) w.kept :=
  fun _ h => (w.strip_iff.mp h).1
theorem strip_sub (v : I.Vertex) : sub (w.strip v) w.U := sub_trans (w.strip_kept v) w.kept_sub
theorem same_level {v u t : I.Vertex} (hu : w.strip v u = true) (ht : w.strip v t = true) :
    ∀ d ∈ w.cuts, w.high d u = w.high d t :=
  w.zones_spec.mp (w.zones.rep_eq.mp ((w.strip_iff.mp hu).2.trans (w.strip_iff.mp ht).2.symm))

theorem low_iff {u v : I.Vertex} : w.lowSide u v = true ↔
    ∃ d ∈ w.cuts, d.x < w.hor u ∧ w.hor v ≤ d.x := by
  simp [lowSide,high,above,List.any_eq_true,Rat.not_lt]
theorem high_iff {u v : I.Vertex} : w.highSide u v = true ↔
    ∃ d ∈ w.cuts, w.hor u ≤ d.x ∧ d.x < w.hor v := by
  simp [highSide,high,above,List.any_eq_true,Rat.not_lt]
theorem sides_disj (u : I.Vertex) : disj (w.lowSide u) (w.highSide u) := by
  intro v hv
  obtain ⟨d,_,hd,hd'⟩ := w.low_iff.mp hv
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨f,_,hf,hf'⟩ := w.high_iff.mp hh
  grind

theorem retained_eq (u : I.Vertex) :
    w.retained u = diff (diff w.kept (w.lowSide u)) (w.highSide u) := by
  apply BSet.ext
  intro v
  rw [w.retained_iff]
  simp only [diff,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨hv,he⟩
    refine ⟨⟨hv,?_⟩,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro hl
      obtain ⟨d,hd,h1,h2⟩ := w.low_iff.mp hl
      have hh := Bool.eq_iff_iff.mp (he d hd)
      simp only [high,above,decide_eq_true_eq] at hh
      exact Rat.not_lt.mpr h2 (hh.mp h1)
    · apply Bool.eq_false_iff.mpr
      intro hl
      obtain ⟨d,hd,h1,h2⟩ := w.high_iff.mp hl
      have hh := Bool.eq_iff_iff.mp (he d hd)
      simp only [high,above,decide_eq_true_eq] at hh
      exact Rat.not_lt.mpr h1 (hh.mpr h2)
  · rintro ⟨⟨hv,hl⟩,hh⟩
    refine ⟨hv,?_⟩
    intro d hd
    have hn : ¬ (d.x < w.hor u ∧ w.hor v ≤ d.x) :=
      fun h => Bool.false_ne_true (hl.symm.trans (w.low_iff.mpr ⟨d,hd,h⟩))
    have hn' : ¬ (w.hor u ≤ d.x ∧ d.x < w.hor v) :=
      fun h => Bool.false_ne_true (hh.symm.trans (w.high_iff.mpr ⟨d,hd,h⟩))
    apply Bool.eq_iff_iff.mpr
    simp [high,above]
    grind

theorem lower_witness (u : I.Vertex) :
    w.lowSide u = nil ∨ ∃ d ∈ w.cuts, w.lowSide u = compl (w.high d) := by
  let ds := w.cuts.filter (fun d => decide (d.x < w.hor u))
  cases he : argmin (fun d => -d.x) ds with
  | none =>
    left
    apply BSet.ext
    intro v
    simp only [nil,Bool.false_eq_true,iff_false,w.low_iff]
    rintro ⟨d,hd,hx,_⟩
    have hm : d ∈ ds := List.mem_filter.mpr ⟨hd,decide_eq_true hx⟩
    rw [argmin_empty.mp he] at hm
    contradiction
  | some d =>
    obtain ⟨hd,hbest⟩ := argmin_spec he
    obtain ⟨hm,hx⟩ := List.mem_filter.mp hd
    refine .inr ⟨d,hm,?_⟩
    apply BSet.ext
    intro v
    rw [w.low_iff]
    simp only [compl,Bool.not_eq_true',high,above,decide_eq_false_iff_not,Rat.not_lt]
    constructor
    · rintro ⟨e,he,he',hv⟩
      have hb : -d.x ≤ -e.x := hbest e (List.mem_filter.mpr ⟨he,decide_eq_true he'⟩)
      grind
    · exact fun hv => ⟨d,hm,of_decide_eq_true hx,hv⟩

theorem upper_witness (u : I.Vertex) :
    w.highSide u = nil ∨ ∃ d ∈ w.cuts, w.highSide u = w.high d := by
  let ds := w.cuts.filter (fun d => decide (w.hor u ≤ d.x))
  cases he : argmin Slice.x ds with
  | none =>
    left
    apply BSet.ext
    intro v
    simp only [nil,Bool.false_eq_true,iff_false,w.high_iff]
    rintro ⟨d,hd,hx,_⟩
    have hm : d ∈ ds := List.mem_filter.mpr ⟨hd,decide_eq_true hx⟩
    rw [argmin_empty.mp he] at hm
    contradiction
  | some d =>
    obtain ⟨hd,hbest⟩ := argmin_spec he
    obtain ⟨hm,hx⟩ := List.mem_filter.mp hd
    refine .inr ⟨d,hm,?_⟩
    apply BSet.ext
    intro v
    rw [w.high_iff]
    simp only [high,above,decide_eq_true_eq]
    constructor
    · rintro ⟨e,he,he',hv⟩
      exact le_lt (hbest e (List.mem_filter.mpr ⟨he,decide_eq_true he'⟩)) hv
    · exact fun hv => ⟨d,hm,of_decide_eq_true hx,hv⟩

end Instance.Site
end ConstrainedForest
