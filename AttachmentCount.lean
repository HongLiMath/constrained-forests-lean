import WeightedPotential
/-! Contacts of a selected list with the children of a merger.
Only crossings of the parent from outside are inherited. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Off Strata Kruskal BSet
variable {I : Instance} (xs : List (Link I)) (q : Branch I.n) (A : I.Cut)
def arrivals := rs xs fun e => ind (e.across A)
def hasEntry := xs.any (fun e => e.across A)
def crowd := arrivals xs A - ind (hasEntry xs A)
def attached := xs.any (fun e => e.enters q && e.across A)
def occupied := rs q.kids (fun C => ind (attached xs q C))
def branchesAt := rs xs (fun e => ind (e.localAt q))

theorem crowd_nn : 0 ≤ crowd xs A :=
  (show ∀ a b : Rat, b ≤ a → 0 ≤ a-b by intros; grind) _ _ (any_count xs _)
theorem crowd_empty (he : ∀ i ∈ xs, i.across A = false) : crowd xs A = 0 := by
  have hn : hasEntry xs A = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨i,hi,hi'⟩ := List.any_eq_true.mp hh
    exact Bool.noConfusion ((he _ hi).symm.trans hi')
  rw [crowd,arrivals,hn,rs_eq_zero (fun i hi => by rw [he i hi]; rfl)]
  decide +kernel

variable {q A} {e : Link I}
theorem Link.entry_unowned (he : e.enters q = true) : e.localAt q = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hh).1
  simp [enters,hx,hy] at he

theorem Link.single_entry (hl : q.Legal) (e : Link I) :
    rs q.kids (fun A => ind (e.enters q && e.across A)) = ind (e.enters q) := by
  cases he : e.enters q with
  | false => simp
  | true =>
    have hn := e.entry_unowned he
    unfold Link.localAt at hn
    simp only [Bool.true_and,Link.across,hl.cut,hn]
    unfold enters at he
    rw [he]
    simp

theorem occupied_arrivals (hl : q.Legal) : occupied xs q ≤ arrivals xs q.top := by
  have ht : occupied xs q ≤ rs q.kids (fun A =>
      rs xs (fun i => ind (i.enters q && i.across A))) := rs_mono fun _ _ => any_count xs _
  rw [rs_swap q.kids xs (fun A i => ind (i.enters q && i.across A))] at ht
  apply Rat.le_trans ht
  exact rs_mono (fun i _ => by rw [Link.single_entry hl]; exact Rat.le_refl)

theorem arrivals_cut (hl : q.Legal) :
    rs q.kids (arrivals xs) = arrivals xs q.top + 2*branchesAt xs q := by
  unfold arrivals branchesAt
  rw [rs_swap q.kids xs (fun A e => ind (e.across A)),← rs_smul,← rs_add]
  exact rs_congr fun i _ => hl.cut _ _

theorem children_active (hl : q.Legal) :
    ind (hasEntry xs q.top) ≤ rs q.kids (fun A => ind (hasEntry xs A)) := by
  apply any_le (rs_nonneg fun _ _ => ind_nonneg _)
  intro e he he'
  have hs : rs q.kids (fun A => ind (e.across A)) ≤ rs q.kids (fun A => ind (hasEntry xs A)) :=
    rs_mono (fun _ _ => ind_mono (fun hh => List.any_eq_true.mpr ⟨e,he,hh⟩))
  have hc : e.enters q = true := he'
  have ht := e.entry_unowned hc
  unfold Link.localAt at ht
  unfold Link.across at he'
  simp only [Link.across,hl.cut,ht,he',ind_true,ind_false,Rat.mul_zero,Rat.add_zero] at hs
  exact hs

theorem active_covers (q : Branch I.n) :
    occupied xs q ≤ rs q.kids (fun A => ind (hasEntry xs A)) :=
  rs_mono fun _ _ => any_mono fun _ hi he => ⟨hi,(Bool.and_eq_true _ _ |>.mp he).2⟩
end ConstrainedForest.Instance.TrailSystem
