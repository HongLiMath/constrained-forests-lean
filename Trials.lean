import PortPurchase
/-! Reduction to actual trial outputs. A tested row carries only its family
membership. Violation is decided on the given capacity vector. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
namespace Instance
variable (I : Instance)
abbrev TestRow := {r : I.Row // I.PaperRow r}

structure Batch where
  trials : List I.Edges
  rows : List I.TestRow

namespace Batch
variable {I : Instance} (b : I.Batch)

def violated (y : I.Point) := b.rows.find? (fun r => decide (r.val.dot y < 2*(r.val.rhs:Rat)))
def Passes (y : I.Point) := ∀ r ∈ b.rows, 2*(r.val.rhs:Rat) ≤ r.val.dot y

theorem pass_iff (y : I.Point) : b.violated y = none ↔ b.Passes y := by
  rw [violated,List.find?_eq_none]
  simp only [decide_eq_true_eq,Passes]
  constructor
  · intro h r hr
    have := h r hr
    grind
  · intro h r hr
    have := h r hr
    grind

def action (w : I.Site) : I.Action := match b.violated w.y with
  | some r => .separate r.val
  | none => .merge (w.plan b.trials)
end Batch

structure Comparison (p : Prices) : Prop where
  strip : 0 ≤ p.Y ∧ p.W ≤ (2+110*lambdaCF)*p.Y
  tree : p.TreeBounds
  exchanges : p.Table
  growth : ∀ x ∈ p.outside, p.Y ≤ x+p.J+p.pre+2*p.H

abbrev Trials := (J : Instance) → J.Site → J.Batch

def TrialGoal (A : Trials) : Prop :=
  ∀ (J : Instance) (w : J.Site), w.Good →
    (A J w).Passes w.y → w.Close (A J w).trials → ∃ p, Comparison p

def tryRegion (A : Trials) : RegionRule :=
  fun J y R =>
    if hz : J.f R.U = false then
      let w : J.Site := ⟨y,R,hz⟩
      (A J w).action w
    else .separate (J.cutRow R.U)

theorem Batch.merge_ok {w : I.Site} (h : w.Good) (b : I.Batch)
    (k : w.Close b.trials → ∃ p, Comparison p) :
    (w.plan b.trials).Sound gain w.y := by
  have hx : ∃ p, w.Close b.trials → Comparison p := by
    by_cases hc : w.Close b.trials
    · obtain ⟨p,hp⟩ := k hc
      exact ⟨p,fun _ => hp⟩
    · exact ⟨blankPrices,fun a => False.elim (hc a)⟩
  obtain ⟨p,hp⟩ := hx
  have hnear : (w.record b.trials p).Near gain → Comparison p :=
    fun hn => hp ((w.close_iff _ _).mp hn)
  exact h.plan_sound _ p ⟨h.accounting _ p,fun hn => (hnear hn).strip,
    fun hn => (hnear hn).tree,fun hn => (hnear hn).exchanges,fun hn => (hnear hn).growth⟩

theorem trials_correct {A : Trials} (ha : TrialGoal A) : RegionGoal (tryRegion A) := by
  intro J y R hy hl hc h
  let w : J.Site := ⟨y,R,h.zero⟩
  have hw : w.Good := ⟨hy,hl,hc,h⟩
  dsimp only [tryRegion]
  rw [dif_pos h.zero]
  change J.Justified gain w.y ((A J w).action w)
  unfold Batch.action
  cases he : (A J w).violated w.y with
  | some r =>
    have hv := List.find?_some he
    exact ⟨r.property,of_decide_eq_true hv⟩
  | none =>
    exact (A J w).merge_ok J hw (ha J w hw (((A J w).pass_iff w.y).mp he))

theorem byTrials_spec (h : I.feasible all) {A : Trials} {trees : CutTrees}
    {cuts : MinCutSolver} (mc : MinimumCut cuts) (gh : GomoryHu trees) (ha : TrialGoal A) :
    let alg := I.viaRule (guarded trees (regional cuts (tryRegion A)))
    let F := I.byRegion h trees cuts (tryRegion A)
    I.feasible F.edges ∧ I.acyclic F.edges ∧
    (∀ H, I.feasible H → F.value ≤ (2-halfPow (10^39))*I.cost H) ∧
    (I.routine gain (I.seed h) alg).calls gain ≤ 21307*I.N*I.N*I.N*I.N :=
  I.byRegion_spec h mc gh (trials_correct ha)
end Instance
end ConstrainedForest
#print axioms ConstrainedForest.Instance.byTrials_spec
