import TwoCover
/-! The comparison graph pays the total growth up to the last active times of at most two components. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable {I : Instance} {S X : I.Cut} {F M : I.Edges} {x z u : I.Vertex}
    {B : I.Partition} {qs : I.History} {a : I.EventState}

theorem active_intervals (I : Instance) (qs : I.History) (x : I.Vertex) :
    rs qs (fun q => q.dt*ind (I.activeAt q.partition x))=I.time qs-I.idle qs x := by
  rw [time,idle,←rs_sub]
  apply rs_congr
  intro q _
  unfold Event.idle
  cases I.activeAt q.partition x <;> simp <;> grind

theorem TwoCover.growth (h : I.TwoCover S F x z)
    (hg : I.Grows M I.initial qs a) (hm : sub F M)
    (hs : a.B.stable S) (hx : S x=true) (hz : S z=true) :
    I.localGrowth S qs≤I.cost F+2*portion S (I.last a.B qs) := by
  have ht := rs_mono (xs:=qs) fun q hq => Rat.mul_le_mul_of_nonneg_left
    (h.interval (q.partition.mono (hg.event_props hq).2.2.2 hs)) (hg.event_props hq).1
  simp only [Rat.mul_add,rs_add] at ht
  rw [←I.load_charge,I.active_intervals,I.active_intervals] at ht
  have he : pairCost (I.integral F) (I.load qs)≤I.cost F := by
    rw [←I.price_actual]
    apply hg.weighted_load (fun _ => ind_nonneg _)
    intro e he
    cases hb : F e
    · change 0<ind (F e) at he
      rw [hb,ind_false] at he
      exact False.elim (Rat.lt_irrefl he)
    exact hm _ hb
  have hu (v : I.Vertex) (hv : S v=true) : I.time qs-I.idle qs v≤portion S (I.last a.B qs) :=
    Rat.le_trans (hg.active_last v) (portion_ge hg.last_nonneg
      (((a.B.stable_rep S).mp hs v).trans hv))
  exact (show ∀ y p x z c t : Rat, y≤p+x+z → p≤c → x≤t → z≤t → y≤c+2*t by intros;grind)
    _ _ _ _ _ _ ht he (hu _ hx) (hu _ hz)
end ConstrainedForest.Instance
