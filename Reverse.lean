import Rewind
/-! Reverse expansion for one additional net. -/
set_option autoImplicit false
namespace ConstrainedForest
namespace BSet
variable {α : Type}
theorem nil_left (A : BSet α) : cup nil A = A := by funext x; simp [cup,nil]
theorem nil_right (A : BSet α) : cup A nil = A := by funext x; simp [cup,nil]
theorem nil_sub (A : BSet α) : sub nil A := by intro v h; contradiction
end BSet
namespace Instance
open BSet
variable (I : Instance)

theorem back_plain (f : I.Need) (p : Proper f) (q : I.Event) :
    I.backGraph f p nil q = (I.withNeed f p).compressed q.partition := by
  unfold backGraph
  rw [I.need_components,nil_left]
  rfl

def requestCharge (R : List (Fin I.n)) (q : I.Event) : Rat :=
  2*I.count q.partition - 2 + rs R (fun u => ind (!(I.activeAt q.partition u)))

theorem request_sum (R : List (Fin I.n)) (qs : I.History) :
    rs qs (fun q => q.dt*I.requestCharge R q) =
      2*I.growth qs - 2*I.time qs + rs R (I.idle qs) := by
  unfold growth time idle
  rw [rs_swap R qs,← rs_smul,← rs_smul,← rs_sub,← rs_add]
  apply rs_congr
  intro q _
  simp only [requestCharge,Event.idle,Event.gainTime,rs_smul]
  grind

def restore (R : List (Fin I.n)) (qs : I.History) (X : I.Edges) :=
  I.rewind (I.augment R) (I.augment_proper R) nil qs X

theorem request_degree {q : I.Event} (R : List (Fin I.n)) {H : I.Edges}
    (hu : ¬I.feasible q.now.F)
    (hm : (I.backGraph (I.augment R) (I.augment_proper R) nil q).minimal H) :
    (I.compressed q.partition).activeDegree H (I.act q.partition) ≤ I.requestCharge R q := by
  unfold backGraph at hm
  rw [I.need_components,nil_left] at hm
  let A := I.act q.partition
  let L := I.exceptional q.partition R
  let J := (I.extraNet R).compressed q.partition
  have ht : ∀ v, J.f (Proper.singleton v) = true → A v = true ∨ L v = true := by
    intro v hv
    rcases I.extra_active (B:=q.partition) (R:=R) v hv with h | ⟨u,hu,he⟩
    · exact .inl h
    · cases ha : I.act q.partition v with
      | true => exact .inl ha
      | false =>
        right
        simp [L,exceptional,ha,List.any_eq_true]
        exact ⟨u,hu,he⟩
  obtain ⟨v,hv⟩ := I.act_if_unfinished hu
  have hn : J.f (Proper.singleton v) = true := by
    change (I.act q.partition v || splits (q.partition.fiber v) R) = true
    exact (Bool.or_eq_true _ _).mpr (.inl hv)
  have hd := J.degree_one hm ht ⟨v,hn⟩
  exact Rat.le_trans hd (Rat.add_le_add_left.mpr (I.exception_count _ _))

theorem restore_spec {M X : I.Edges} {t : I.EventState} {qs : I.History}
    (grow : I.Grows M I.initial qs t) (R : List (Fin I.n))
    (hx : (I.extraNet R).feasible (cup t.F X)) (hs : sub X M) :
    let H := I.restore R qs X
    (I.extraNet R).feasible H ∧ sub H M ∧
    I.cost H ≤ I.priceOf X t.d + (2*I.growth qs - 2*I.time qs + rs R (I.idle qs)) := by
  have hf : (I.extraNet R).feasible (cup (cup nil t.F) X) := by rwa [nil_left]
  have h := rewind_bound (I:=I) (f:=I.augment R) (p:=I.augment_proper R) (J:=nil) grow
    (sub_refl M) grow.terminal_ok.1.restricted hf hs (I.requestCharge R)
    (fun _ hq _ _ hm => I.request_degree R (grow.at_event hq).2.1 hm)
  dsimp only [initial] at h
  rw [nil_left,nil_left,I.price_actual,I.request_sum] at h
  exact h

end Instance
end ConstrainedForest
