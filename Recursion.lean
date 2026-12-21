import Outer
import Surcharge
/-! Contraction recursion, with actual transformations of the capacity,
edge and requirement data. The number of internal calls is bounded using
the number of terminals. No infinite recursion or oracle for OPT. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

abbrev Outcome := Sum I.Edges I.Row

def normal (y : I.Point) : Prop := ∃ x, I.inBox x ∧ I.gridPoint x = y

theorem normal_nonneg {y : I.Point} (hy : I.normal y) : ∀ e, 0 ≤ y e := by
  obtain ⟨x,hx,rfl⟩ := hy
  exact I.grid_nonneg (fun e => (hx e).1)

def Judgement (g : Rat) (y : I.Point) : I.Outcome → Prop
  | .inl F => I.feasible F ∧ Expansion g (I.weight y) (I.cost F)
  | .inr r => I.PaperRow r ∧ r.dot y < 2*(r.rhs:Rat)

structure Plan where
  region : I.Cut
  hub : Fin I.n
  extra : I.Point
  nonnegative : ∀ e, I.cutBit region e = true → 0 ≤ extra e
  recover : I.Edges → I.Edges

namespace Plan
variable {I : Instance} (p : I.Plan)

def child : Instance := I.contract p.region p.hub p.extra p.nonnegative

def expand : p.child.Outcome → I.Outcome
  | .inl F => .inl (cup (I.outer p.region F) (p.recover F))
  | .inr r => .inr (I.liftRow (I.squash p.region p.hub) (I.nextPrice p.region p.extra)
    (I.nextPrice_nonneg p.nonnegative) r)

structure Sound (g : Rat) (y : I.Point) : Prop where
  hub_mem : p.region p.hub = true
  hub_terminal : Proper.terminal I.f p.hub = true
  second : ∃ b, p.hub ≠ b ∧ p.region b = true ∧ Proper.terminal I.f b = true
  zero : I.f p.region = false
  internal : ∀ F, (I.restricted p.region zero).feasible (p.recover F)
  connects : ∀ F, I.connects p.region F (p.recover F)
  accounting : ∃ s : Local, s.K = I.dropCost p.region y p.extra ∧ s.Construction g ∧
    ∀ F, Purchase s (I.cost (p.recover F)) (I.boundary p.region (I.integral F) p.extra)

theorem decreases {g : Rat} {y : I.Point} (h : p.Sound g y) :
    p.child.terminals + 2 ≤ I.terminals := by
  obtain ⟨b,hne,hb,ht⟩ := h.second
  exact I.terminal_drop _ _ h.hub_mem hb hne h.hub_terminal ht h.zero

theorem child_normal {y : I.Point} (h : I.normal y) : p.child.normal y := h

theorem propagate {g : Rat} {y : I.Point} (h : p.Sound g y)
    {ans : p.child.Outcome} (hc : p.child.Judgement g y ans) :
    I.Judgement g y (p.expand ans) := by
  cases ans with
  | inl F =>
    obtain ⟨s,hk,hdata,hpaid⟩ := h.accounting
    obtain ⟨hf,hex⟩ := hc
    constructor
    · exact I.expand_feasible h.hub_mem h.zero _ _ hf (h.internal F) (h.connects F)
    · have hdrop : s.K = I.weight y-p.child.weight y :=
        hk.trans (I.actual_drop p.region p.hub y p.extra p.nonnegative)
      exact .step _ _ _ _ _ _ s hdrop hdata hex (hpaid F)
        (I.expand_cost p.region p.hub F _ p.extra p.nonnegative)
  | inr r =>
    obtain ⟨hr,hviol⟩ := hc
    exact ⟨I.lift_paper _ _ _ hr,hviol⟩
end Plan

inductive Action where
  | separate (r : I.Row)
  | merge (p : I.Plan)

abbrev Rule := (J : Instance) → J.Point → J.Action

def Justified (g : Rat) (y : I.Point) : I.Action → Prop
  | .separate r => I.Judgement g y (.inr r)
  | .merge p => p.Sound g y

/-- The local mathematical goal. This is a quantified statement, never
postulated in the trusted environment. -/
def LocalGoal (g : Rat) (rule : Rule) : Prop :=
  ∀ (J : Instance) (y : J.Point), J.normal y → 1 ≤ (J.N:Rat)*(g*g) →
    ¬J.feasible nil → J.Justified g y (rule J y)

def recurse (rule : Rule) : Nat → (J : Instance) → J.Point → J.Outcome
  | 0, _, _ => .inl nil
  | k+1, J, y =>
    if J.test nil then .inl nil
    else
      match rule J y with
      | .separate r => .inr r
      | .merge p => p.expand (recurse rule k p.child y)

theorem done_ok {g : Rat} {y : I.Point} (hy : I.normal y) (he : I.feasible nil) :
    I.Judgement g y (.inl nil) := by
  have h0 : 0 ≤ I.weight y :=
    rs_nonneg (xs:=List.finRange I.m) (f:=fun e => I.price e*y e)
      (fun e _ => Rat.mul_nonneg (I.nonneg e) (I.normal_nonneg hy e))
  have hz : I.cost nil = 0 := by
    rw [I.cost_sum]
    exact rs_eq_zero (by intro e _; simp [nil])
  refine ⟨he,?_⟩
  rw [hz]
  exact .done _ h0

theorem recurse_ok {g : Rat} {rule : Rule} (h : LocalGoal g rule)
    (k : Nat) (J : Instance) (y : J.Point) (hy : J.normal y)
    (hsize : 1 ≤ (J.N:Rat)*(g*g)) (hk : J.terminals < k) :
    J.Judgement g y (recurse rule k J y) := by
  induction k generalizing J with
  | zero => omega
  | succ k ih =>
    rw [recurse]
    split
    next he => exact J.done_ok hy ((J.test_spec _).mp he)
    next hn =>
      have hgood := h J y hy hsize (fun hf => hn ((J.test_spec _).mpr hf))
      cases hr : rule J y with
      | separate r => rw [hr] at hgood; exact hgood
      | merge p =>
        rw [hr] at hgood
        change p.Sound g y at hgood
        have dec := p.decreases hgood
        exact p.propagate hgood (ih p.child y (p.child_normal hy) hsize (by omega))

def viaRule (rule : Rule) : I.Rounder :=
  fun x => recurse rule (I.terminals+1) I (I.gridPoint x)

theorem obtain_rounder {g : Rat} {rule : Rule} (h : LocalGoal g rule) :
    I.Rounds g (I.viaRule rule) := by
  intro x hx hsize
  have ok := recurse_ok h (I.terminals+1) I (I.gridPoint x) ⟨x,hx,rfl⟩ hsize (by omega)
  change I.Judgement g (I.gridPoint x) (I.viaRule rule x) at ok
  cases ho : I.viaRule rule x with
  | inl F => rw [ho] at ok; exact ok
  | inr r =>
    rw [ho] at ok
    obtain ⟨hp,hh⟩ := ok
    refine ⟨hp,I.row_lift_grid hp Rat.le_refl ?_⟩
    simpa only [Rat.mul_one] using hh

theorem reduce_to_local (seed : I.Forest) (rule : Rule)
    (gw : I.seedGW seed) (hr : LocalGoal gain rule) :
    I.feasible (I.solve seed (I.viaRule rule)).edges ∧
    I.acyclic (I.solve seed (I.viaRule rule)).edges ∧
    (∀ F, I.feasible F → (I.solve seed (I.viaRule rule)).value ≤
      (2-halfPow (10^39))*I.cost F) ∧
    (I.routine gain seed (I.viaRule rule)).calls gain ≤ 21307*I.N*I.N*I.N*I.N :=
  I.reduce_to_rounding seed _ gw (I.obtain_rounder hr)

end ConstrainedForest.Instance
#print axioms ConstrainedForest.Instance.reduce_to_local
