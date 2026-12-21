import BridgePath
/-! Bottleneck bound for the unmodified terminal metric. Every terminal
split admits an actual cross-connection at the stated price. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
theorem margin_arith {l r : Rat} (hl : 11000*l ≤ 1) (hr : r ≤ 2+7*l) :
    0 < (2-l)-r/2 ∧ 2 ≤ 3*((2-l)-r/2) := by
  have := twice_half r
  grind
theorem sep_margin {p a r t : Rat} (hl : t ≤ p+a) (hr : t ≤ p+r-a) :
    t-r/2 ≤ p := by have := twice_half r; grind
theorem sep_loose {d k R : Rat} (hd : 0 ≤ d) (hk : 2 ≤ 3*k) (hr : d*k ≤ R) : d ≤ 3*R/2 := by
  have := Rat.mul_le_mul_of_nonneg_left hk hd
  have := twice_half (3*R)
  grind
namespace Instance.Site
variable {I : Instance} (w : I.Site)
def floorCut (v : I.Vertex) := thresholdCF - I.capY w.y (w.strip v) / 2
def maxPrice (v : I.Vertex) := 3*w.Rcost v/2 + 4*w.Tpart v
def StripSplit (v : I.Vertex) (X : I.Cut) : Prop :=
  (∃ u, w.localTerm v u = true ∧ X u = true) ∧ (∃ b, w.localTerm v b = true ∧ X b = false)

theorem used_of_local {v b : I.Vertex} (hb : w.localTerm v b = true) : w.used v = true := by
  obtain ⟨hu,ht⟩ := (I.trace_in _ _).mp hb
  exact w.zones.onto_iff.mpr ⟨b,(I.trace_in _ _).mpr ⟨w.strip_sub v _ hu,ht⟩,(w.strip_iff.mp hu).2⟩

theorem max_sum_eq : rs (List.finRange I.n) w.maxPrice =
    3*rs (List.finRange I.n) w.Rcost/2 + 4*rs (List.finRange I.n) w.Tpart := by
  unfold maxPrice
  rw [rs_add,rs_smul]
  have hd : ∀ x : Rat, 2*(x/2) = x := twice_half
  have hsum : 2*rs (List.finRange I.n) (fun v => 3*w.Rcost v/2) =
      3*rs (List.finRange I.n) w.Rcost := by
    rw [← rs_smul,← rs_smul]
    exact rs_congr (fun _ _ => hd _)
  have := hd (3*rs (List.finRange I.n) w.Rcost)
  grind
namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem trail (v : I.Vertex) :
    I.TrailCosts (w.available v) (w.localTerm v) w.finish.d w.credit (w.Tpart v) := by
  constructor
  · exact h.time_part_nonneg v
  · exact fun e he => h.nonneg_d _ (w.available_sub v e he)
  · exact fun e _ => h.growing.spent_bound e
  · exact fun _ hb => (h.credit_bounds (w.local_term_mem hb)).2
  · intro e he u hu hp
    obtain ⟨hl,hr,_⟩ := w.edge_in he
    apply h.nearby _ hp
    rcases hu with rfl | rfl <;> assumption
theorem max_nonneg (v : I.Vertex) : 0 ≤ w.maxPrice v := by
  have := h.R_nonneg v
  have := h.time_part_nonneg v
  have := twice_half (3*w.Rcost v)
  unfold maxPrice
  grind
end Good
namespace Narrow
variable {w : I.Site} (h : w.Narrow)
include h

theorem floor_pos {v : I.Vertex} (hv : w.used v = true) :
    0 < w.floorCut v ∧ 2 ≤ 3*w.floorCut v :=
  margin_arith lambda_small (h.strip_cap hv)
theorem floor_bound {v a b : I.Vertex} {X : I.Cut} (ha : w.localTerm v a = true)
    (hb : w.localTerm v b = true) (hx : X a = true) (hy : X b = false) :
    w.floorCut v ≤ I.pCut (w.strip v) w.y X := by
  have h1 := (h.internal_cut ha hb hx hy).1
  have h2 := (h.internal_cut (X:=compl X) hb ha (by simp [compl,hy]) (by simp [compl,hx])).1
  rw [← I.cut_partition] at h2
  change thresholdCF ≤ I.capY w.y (diff (w.strip v) X) at h2
  rw [I.other_partition] at h2
  exact sep_margin h1 h2

theorem terminal_distance {v a b : I.Vertex}
    (ha : w.localTerm v a = true) (hb : w.localTerm v b = true) :
    I.Links (w.available v) a b ∧
    I.dist (w.available v) w.finish.d a b * w.floorCut v ≤ w.Rcost v :=
  I.capacity_distance h.toGood.nonneg (h.toGood.trail v).nonneg
    (h.floor_pos (w.used_of_local ha)).1 (fun _ hb' ha' => h.floor_bound hb ha hb' ha')

theorem bottleneck {v : I.Vertex} {X : I.Cut} (hs : w.StripSplit v X) :
    I.Bridge (w.available v) (w.localTerm v) X (w.maxPrice v) := by
  obtain ⟨⟨a,ha,hx⟩,b,hb,hy⟩ := hs
  obtain ⟨hl,he⟩ := h.terminal_distance ha hb
  have tr := h.toGood.trail v
  have hm := tr.bridge ha hb hx hy hl (h.toGood.credit_bounds (w.local_term_mem hb)).1
  have hb' := sep_loose (I.dist_pos_or_zero tr.nonneg a b)
    (h.floor_pos (w.used_of_local ha)).2 he
  exact I.bridge_mono hm (Rat.add_le_add_right.mpr hb')

theorem price_sum : rs (List.finRange I.n) w.maxPrice ≤ 20*w.allowance := by
  rw [w.max_sum_eq]
  have := h.residual_bound
  have := h.toGood.time_sum
  have := h.time_le
  have := h.budget
  have := twice_half (3*rs (List.finRange I.n) w.Rcost)
  grind
end Narrow
end Instance.Site
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Narrow.bottleneck
