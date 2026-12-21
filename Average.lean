import CombineStrips
/-! Simultaneous choice of one positive-growth strip for the analysis.
The algorithm retains every strip and has no input selecting this index. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ConstrainedForest
open BSet

theorem some_below {n : Nat} {x y : Fin n → Rat} {k : Rat}
    (hk : 0 < k) (hx : ∀ v, 0 ≤ x v)
    (hs : rs (List.finRange n) x < k*rs (List.finRange n) y) :
    ∃ v, 0 < y v ∧ x v ≤ k*y v := by
  have ht : 0 < rs (List.finRange n) (fun i => k*y i-x i) := by
    rw [rs_sub,rs_smul]; grind
  obtain ⟨v,_,hv⟩ := rs_pos ht
  refine ⟨v,?_,by grind⟩
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp hn) (Rat.le_of_lt hk)
  have := hx v
  grind

theorem sum_lower_bound {l Y F C E R P T : Rat} (hp : 0 < l*Y) (hf : C ≤ F)
    (h0 : 2*Y-C ≤ l*Y) (he : E ≤ l*Y) (hr : R ≤ 10*(l*Y))
    (hm : P ≤ 20*(l*Y)) (ht : T ≤ l*Y) :
    2*Y-F+E+R+P+T < (100*l)*Y := by grind

namespace Instance
namespace Site
variable {I : Instance} (w : I.Site)
def incumbent (v : I.Vertex) (b : I.Batch) := I.cost (w.localBest v b.trials)
def penalty (v : I.Vertex) (b : I.Batch) :=
  (2*w.Ypart v-w.incumbent v b)+w.Epart v+w.Rcost v+w.maxPrice v+w.Tpart v

structure Focus (v : I.Vertex) (b : I.Batch) : Prop extends w.Narrow where
  growth : 0 < w.Ypart v
  tight : w.penalty v b ≤ 100*lambdaCF*w.Ypart v
  pass : b.Passes w.y

namespace Good
variable {w : I.Site} (h : w.Good)
include h
theorem baseline (v : I.Vertex) (b : I.Batch) : w.incumbent v b ≤ 2*w.Ypart v :=
  (h.selection_spec (fun _ => b) v).2.2

theorem penalty_nonneg (v : I.Vertex) (b : I.Batch) : 0 ≤ w.penalty v b := by
  have := h.baseline v b
  have := h.excess_part_nonneg v
  have := h.R_nonneg v
  have := h.max_nonneg v
  have := h.time_part_nonneg v
  unfold penalty
  grind

theorem pick_strip {b : I.Vertex → I.Batch} (hp : (w.combine b).Passes w.y)
    (hc : w.Close (w.combine b).trials) : ∃ v, w.Focus v (b v) := by
  obtain ⟨hn,hgap⟩ := h.narrow hc
  have ht : rs (List.finRange I.n) (fun i => w.penalty i (b i)) <
      (100*lambdaCF)*rs (List.finRange I.n) w.Ypart := by
    unfold penalty
    simp only [rs_add,rs_sub,rs_smul,hn.growth_sum]
    exact sum_lower_bound hn.budget (hn.combine_cost b) hgap
      (Rat.le_trans h.excess_sum hn.excess_le) hn.residual_bound hn.price_sum
      (Rat.le_trans h.time_sum hn.time_le)
  obtain ⟨v,hy,hp'⟩ := some_below (Rat.mul_pos (by decide +kernel) lambda_pos)
    (fun i => h.penalty_nonneg _ (b i)) ht
  exact ⟨v,hn,hy,hp',w.passes_strip hp v⟩
end Good

namespace Focus
variable {w : I.Site} {v : I.Vertex} {b : I.Batch} (h : w.Focus v b)
include h
theorem occupied : w.used v = true := h.toNarrow.used_of_growth h.growth

theorem actual_comparison {F : I.Edges} (hm : F ∈ b.trials)
    (hf : w.satisfies v F) (hs : sub F (w.available v)) :
    w.incumbent v b ≤ I.cost F := h.toGood.local_best_le (List.mem_cons_of_mem _ hm) hf hs

theorem bounds :
    2*w.Ypart v-w.incumbent v b ≤ 100*lambdaCF*w.Ypart v ∧
    w.Epart v+w.Rcost v ≤ 100*lambdaCF*w.Ypart v ∧
    w.maxPrice v+w.Tpart v ≤ 100*lambdaCF*w.Ypart v ∧
    w.Icost v ≤ (2+100*lambdaCF)*w.Ypart v := by
  have hh : ∀ y c e r p t i l : Rat, c ≤ 2*y → 0 ≤ e → 0 ≤ r → 0 ≤ p → 0 ≤ t →
      i ≤ 2*y+e+r → 2*y-c+e+r+p+t ≤ 100*l*y →
      2*y-c ≤ 100*l*y ∧ e+r ≤ 100*l*y ∧ p+t ≤ 100*l*y ∧ i ≤ (2+100*l)*y := by
    intros
    grind
  exact hh _ _ _ _ _ _ _ _ (h.toGood.baseline _ _) (h.toGood.excess_part_nonneg v)
    (h.toGood.R_nonneg v) (h.toGood.max_nonneg v) (h.toGood.time_part_nonneg v)
    (h.toGood.price_strip v) h.tight
end Focus
end Site

abbrev StripRule := (J : Instance) → J.Site → J.Vertex → J.Batch
def allStrips (A : StripRule) : Trials := fun I w => w.combine (A I w)
def StripGoal (A : StripRule) : Prop :=
  ∀ (I : Instance) (w : I.Site) (v : I.Vertex), w.Focus v (A I w v) → ∃ p, Comparison p

theorem strips_correct {A : StripRule} (h : StripGoal A) : TrialGoal (allStrips A) := by
  intro I w hw hp hc
  obtain ⟨v,hv⟩ := hw.pick_strip (b:=A I w) hp hc
  exact h I w v hv
end Instance
end ConstrainedForest
#print axioms ConstrainedForest.Instance.Site.Good.pick_strip
