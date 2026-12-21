import Demand
/-! Reverse pruning with a fixed purchased set and an independent proper
pruning demand. The price is charged at the original growth rates. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

theorem point_price (e : Fin I.m) (c : I.Point) :
    I.priceOf (Proper.singleton e) c = c e := by
  unfold priceOf pairCost
  rw [rs_one (a:=e)]
  · simp [integral,Proper.singleton]
  · intro d hd
    have he : (d == e) = false := by simp [hd]
    simp [integral,Proper.singleton,he]

theorem step_price (q : I.Event) (F : I.Edges) :
    I.priceOf F q.now.d = I.priceOf F q.next.d +
      q.dt*(I.compressed q.partition).activeDegree F (I.act q.partition) := by
  rw [← I.rate_sum]
  unfold priceOf pairCost
  rw [← rs_smul,← rs_add]
  apply rs_congr
  intro e _
  change ind (F e)*q.now.d e =
    ind (F e)*(q.now.d e - q.dt*I.rate q.partition e) + q.dt*(ind (F e)*I.rate q.partition e)
  grind

theorem join_after (q : I.Event) (J X : I.Edges) :
    cup (cup J q.next.F) X =
      cup (cup J q.now.F) (cup (Proper.singleton q.edge) X) := by
  funext d
  simp [Event.next,EventState.after,cup,Bool.or_assoc]

theorem need_components (f : I.Need) (p : Proper f) (F : I.Edges) :
    (I.withNeed f p).components F = I.components F := by
  change (I.withNeed f p).build (Blocks.byLabel id) ((List.finRange I.m).filter F) =
    I.build (Blocks.byLabel id) ((List.finRange I.m).filter F)
  generalize (List.finRange I.m).filter F = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [build, build, ih]
    rfl

def backGraph (f : I.Need) (p : Proper f) (J : I.Edges) (q : I.Event) : Instance :=
  (I.withNeed f p).compressed ((I.withNeed f p).components (cup J q.now.F))

def undo (f : I.Need) (p : Proper f) (J : I.Edges) (q : I.Event) (X : I.Edges) :
    I.Edges := (I.backGraph f p J q).thin (cup (Proper.singleton q.edge) X)

def rewind (f : I.Need) (p : Proper f) (J : I.Edges) :
    I.History → I.Edges → I.Edges
  | [], X => X
  | q::qs, X => I.undo f p J q (rewind f p J qs X)

variable {I : Instance} {f : I.Need} {p : Proper f} {J X K M : I.Edges}

theorem undo_ok {q : I.Event}
    (hx : (I.withNeed f p).feasible (cup (cup J q.next.F) X))
    (hq : K q.edge = true) (hs : sub X K) :
    let H := I.undo f p J q X
    (I.withNeed f p).feasible (cup (cup J q.now.F) H) ∧
    sub H K ∧ (I.backGraph f p J q).minimal H ∧
    sub H (cup (Proper.singleton q.edge) X) := by
  rw [I.join_after] at hx
  have hc := ((I.withNeed f p).compressed_feasible _ _).mpr hx
  have ht := ((I.withNeed f p).compressed _).thin_spec hc
  refine ⟨((I.withNeed f p).compressed_feasible _ _).mp ht.2.1.1,?_,ht.2.1,ht.1⟩
  apply sub_trans ht.1
  intro e he
  simp [cup,Proper.singleton] at he
  rcases he with he | he
  · subst e; exact hq
  · exact hs e he

theorem undo_cost {q : I.Event} {H : I.Edges}
    (ho : q.now.Ok M) (hc : q.now.choose M = some q.edge) (hs : sub X M)
    (hsub : sub H (cup (Proper.singleton q.edge) X)) :
    I.priceOf H q.now.d ≤ I.priceOf X q.next.d +
      q.dt*(I.compressed q.partition).activeDegree H (I.act q.partition) := by
  have ha : q.next.Ok M := q.now.step_ok ho hc
  have he : M q.edge = true := (q.now.chosen_gt hc).2.1
  have he0 : q.next.d q.edge = 0 := ha.tight q.edge (q.now.step_new _)
  have heM : sub (Proper.singleton q.edge) M := by
    intro e hh
    simp [Proper.singleton] at hh
    subst e
    exact he
  have hun : sub (cup (Proper.singleton q.edge) X) M := by
    intro e hh
    rcases (Bool.or_eq_true _ _).mp hh with h | h
    · exact heM e h
    · exact hs e h
  have h1 := I.price_subset _ (fun e he => ha.nonneg e (hun e he)) hsub
  have h2 := I.price_union (H:=X) ha.nonneg heM
  rw [I.point_price,he0,Rat.zero_add] at h2
  rw [I.step_price]
  exact Rat.add_le_add_right.mpr (Rat.le_trans h1 h2)

theorem rewind_bound {s t : I.EventState} {qs : I.History}
    (grow : I.Grows M s qs t) (hkm : sub K M) (htk : sub t.F K)
    (hx : (I.withNeed f p).feasible (cup (cup J t.F) X)) (hs : sub X K)
    (charge : I.Event → Rat)
    (hd : ∀ q ∈ qs, ∀ H : I.Edges, sub H K → (I.backGraph f p J q).minimal H →
      (I.compressed q.partition).activeDegree H (I.act q.partition) ≤ charge q) :
    let H := I.rewind f p J qs X
    (I.withNeed f p).feasible (cup (cup J s.F) H) ∧ sub H K ∧
    I.priceOf H s.d ≤ I.priceOf X t.d + rs qs (fun q => q.dt*charge q) := by
  induction grow with
  | stop s _ _ =>
    refine ⟨hx,hs,?_⟩
    change I.priceOf X s.d ≤ I.priceOf X s.d + (0:Rat)
    rw [Rat.add_zero]
    exact Rat.le_refl
  | step s e qs t ho _ hc tail ih =>
    let q : I.Event := ⟨s,e⟩
    obtain ⟨hfeas,hsub,hcost⟩ := ih htk hx (fun r hr => hd r (List.mem_cons_of_mem _ hr))
    let A := I.rewind f p J qs X
    let H := I.undo f p J q A
    have hke : K q.edge = true := htk _ (tail.subset e (s.step_new e))
    obtain ⟨hh,hhk,hm,hsmall⟩ := undo_ok (q:=q) (X:=A) (I:=I) (f:=f) (p:=p) (J:=J)
      hfeas hke hsub
    have hd' := hd q (List.mem_cons_self) H hhk hm
    have hnow : 0 ≤ q.dt := (s.wait_spec ho (argmin_spec hc).1).1
    have hpay := Rat.mul_le_mul_of_nonneg_left hd' hnow
    have hinc := undo_cost (q:=q) (X:=A) (H:=H) ho hc (sub_trans hsub hkm) hsmall
    refine ⟨hh,hhk,?_⟩
    change I.priceOf H q.now.d ≤ I.priceOf X t.d +
      (q.dt*charge q + rs qs (fun r => r.dt*charge r))
    change I.priceOf A q.next.d ≤ I.priceOf X t.d + rs qs (fun r => r.dt*charge r) at hcost
    grind

end ConstrainedForest.Instance
