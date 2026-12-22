import BackupConnector
/-! Local link prices of suppressed nodes split into the ordinary base, child excess, and premium. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def hiddenBook := L.filter fun r => !a r.top
def allBackups := (hiddenBook L a).flatMap (H.backupEdges d M)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h

omit g h in
theorem hidden_iff : q ∈ hiddenBook L a ↔ q ∈ L ∧ a q.top=false := by
  simp [hiddenBook]

omit h in
theorem hidden_weight : rs (hiddenBook L a) Branch.weight ≤ 61*μ*W := by
  apply Rat.le_trans _ g.suppressed
  rw [hiddenBook,rs_filter,waitingSum]
  apply rs_mono
  intro r _
  cases ha : a r.top <;> simp [waiting,ha,Rat.le_refl]

omit h in
theorem ticket_local (hq : q ∈ L) :
    H.localSpend d M q (Link.ticket H d)=
      H.nominal d M q + H.localSpend d M q (Link.extraCost H d) := by
  rw [nominal,←localSpend_add]
  apply rs_congr
  intro i hi
  dsimp only
  rw [Link.extraCost,if_pos (local_fee g.history hq (e:=i) (List.mem_filter.mp hi).2).2]
  rfl

theorem child_credit (hq : q ∈ L) :
    0 ≤ H.kidExcess d M q ∧ H.kidExcess d M q ≤ Strata.cost (H.market d M) q :=
  (h.placed.trial_term h.ready g.history a hq).2

theorem hidden_error :
    rs (hiddenBook L a) (H.kidExcess d M) ≤ 7*ξ*W := by
  apply Rat.le_trans _ g.error
  refine Rat.le_trans (rs_restrict _ (fun _ he => (g.child_credit h he).1)) ?_
  exact rs_mono fun _ he => (g.child_credit h he).2

theorem hidden_extra :
    rs (hiddenBook L a) (fun q => H.localSpend d M q (Link.extraCost H d)) ≤ H.Jex d M := by
  apply Rat.le_trans _ (h.placed.owned_bound h.ready g.history (fun e _ => e.extra_nn H d))
  exact rs_restrict _ fun r _ => rs_nonneg fun i he =>
    Rat.mul_nonneg (h.placed.local_rate_nn h.ready r _ he) (i.extra_nn H d)

theorem ticket_local_upper (hq : q ∈ L) :
    2*H.localSpend d M q (Link.ticket H d) ≤
      2*q.weight + H.kidExcess d M q + 2*H.localSpend d M q (Link.extraCost H d) := by
  have he := (h.placed.trial_term h.ready g.history BSet.nil hq).1
  simp [trialBase,BSet.nil,Branch.tax] at he
  rw [g.ticket_local hq,Branch.weight]
  exact (show ∀ x p k s z : Rat, 0 < p → 2*x ≤ 2*((k-1)*p)+s →
    2*(x+z) ≤ 2*(k*p)+s+2*z by intros;grind)
    _ _ _ _ _ (g.history.member _ hq).2.2.pos he

end Prepared
end ConstrainedForest.Instance.TrailSystem
