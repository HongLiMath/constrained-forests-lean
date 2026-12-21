import RestrictForest
/-! A localized estimate for the very same no-request forest. The mask
is held fixed across the entire reverse run. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable {I : Instance} {f : I.Need} {p : Proper f} {J X K M : I.Edges}
theorem rewind_mask {s t : I.EventState} {qs : I.History}
    (A₀ : I.Edges) (grow : I.Grows M s qs t) (hkm : sub K M) (htk : sub t.F K)
    (hx : (I.withNeed f p).feasible (cup (cup J t.F) X)) (hs : sub X K)
    (charge : I.Event → Rat)
    (hd : ∀ q ∈ qs, ∀ H : I.Edges, sub H K → (I.backGraph f p J q).minimal H →
      (I.compressed q.partition).activeDegree (cap H A₀) (I.act q.partition) ≤ charge q) :
    let H := I.rewind f p J qs X
    (I.withNeed f p).feasible (cup (cup J s.F) H) ∧ sub H K ∧
    I.priceOf (cap H A₀) s.d ≤ I.priceOf (cap X A₀) t.d + rs qs (fun q => q.dt*charge q) := by
  induction grow with
  | stop s _ _ =>
    refine ⟨hx,hs,?_⟩
    change I.priceOf (cap X A₀) s.d ≤ I.priceOf (cap X A₀) s.d + (0:Rat)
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
    have hinc := undo_cost (q:=q) (X:=cap A A₀) (H:=cap H A₀) ho hc
      (sub_trans (cap_left _ _) (sub_trans hsub hkm)) (by
        intro d hd
        obtain ⟨hhd,ha⟩ := (Bool.and_eq_true _ _).mp hd
        rcases (Bool.or_eq_true _ _).mp (hsmall d hhd) with hs | hs
        · exact (Bool.or_eq_true _ _).mpr (.inl hs)
        · exact (Bool.or_eq_true _ _).mpr (.inr ((Bool.and_eq_true _ _).mpr ⟨hs,ha⟩)))
    refine ⟨hh,hhk,?_⟩
    change I.priceOf (cap H A₀) q.now.d ≤ I.priceOf (cap X A₀) t.d +
      (q.dt*charge q + rs qs (fun r => r.dt*charge r))
    change I.priceOf (cap A A₀) q.next.d ≤ I.priceOf (cap X A₀) t.d + rs qs (fun r => r.dt*charge r) at hcost
    grind


variable (I : Instance)
def localCount (S : I.Cut) (B : I.Partition) := mass (cap S (I.act B))
def localGrowth (S : I.Cut) (qs : I.History) :=
  rs qs (fun q => q.dt*I.localCount S q.partition)

theorem compressed_inner {B : I.Partition} {S : I.Cut} (hs : B.stable S) :
    (I.compressed B).inner S = I.inner S := by
  funext e
  change (S (B.rep (I.left e)) && S (B.rep (I.right e))) = _
  rw [(B.stable_rep _).mp hs,(B.stable_rep _).mp hs]
  rfl

theorem compressed_miss {B : I.Partition} {S : I.Cut} {H : I.Edges}
    (hs : B.stable S) (hm : I.misses H S) : (I.compressed B).misses H S := by
  intro e he
  change S (B.rep (I.left e)) = S (B.rep (I.right e))
  rw [(B.stable_rep _).mp hs,(B.stable_rep _).mp hs,hm e he]

theorem mask_degree {t : I.EventState} {q : I.Event} {H : I.Edges} {S : I.Cut}
    (href : q.partition.refines t.B) (hs : sub H t.F) (hst : t.B.stable S)
    (hm : (I.backGraph I.f I.proper nil q).minimal H) :
    (I.compressed q.partition).activeDegree (cap H (I.inner S)) (I.act q.partition) ≤
      2*I.localCount S q.partition := by
  unfold backGraph at hm
  rw [I.need_components,nil_left] at hm
  have ha := q.partition.mono href hst
  have he : I.misses H S := fun e he => (I.components_spec t.F _).mp hst e (hs e he)
  have hh := (I.compressed q.partition).degree_region (I.compressed_miss ha he) hm
  unfold withinF at hh
  rw [I.compressed_inner ha] at hh
  exact hh

theorem ordinary_part {M : I.Edges} {t : I.EventState} {qs : I.History} (grow : I.Grows M I.initial qs t)
    {S : I.Cut} (hst : t.B.stable S) :
    I.cost (I.withinF (I.ordinary qs) S) ≤ 2*I.localGrowth S qs := by
  obtain ⟨ok,hf⟩ := grow.terminal_ok
  have hx : (I.withNeed I.f I.proper).feasible (cup (cup nil t.F) nil) := by
    rw [nil_left,nil_right]
    exact hf
  have ht := (rewind_mask (I:=I) (f:=I.f) (p:=I.proper) (J:=nil) (X:=nil)
    (I.inner S) grow ok.restricted (sub_refl t.F) hx (nil_sub t.F)
    (fun q => 2*I.localCount S q.partition)
    (fun _ hq _ hs hm => I.mask_degree (grow.event_props hq).2.2.2 hs hst hm)).2.2
  have he : cap nil (I.inner S) = nil := by funext e; simp [cap,nil]
  dsimp only [initial] at ht
  rw [I.price_actual,he,I.zero_price,Rat.zero_add] at ht
  apply Rat.le_trans ht
  unfold localGrowth
  rw [← rs_smul]
  apply rs_mono
  intro q _
  grind

end ConstrainedForest.Instance
