import Init
/-!
Theorem 1 of "A Constant Improvement over Two for Constrained Forests
with Proper Requirements".  This file uses only Lean core. All hypotheses
about an implementation occur as parameters. See the accompanying scope
note for the construction obligations and the meaning of the trace.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ConstrainedForest

/- 1. Exact constants. The gigantic powers below are never evaluated. -/
def halfPow (n : Nat) : Rat := (1 / 2 : Rat) ^ n

theorem hp_add (m n : Nat) : halfPow (m+n) = halfPow m * halfPow n := by
  unfold halfPow
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ _ n, Rat.mul_assoc]

theorem hp_pos (n : Nat) : 0 < halfPow n :=
  Rat.pow_pos (by decide +kernel : (0 : Rat) < 1/2)

theorem hp_anti {m n : Nat} (h : m ≤ n) : halfPow n ≤ halfPow m := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    rw [hp_add n 1]
    have h1 : halfPow 1 ≤ 1 := by decide +kernel
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (hp_pos n))
    rw [Rat.mul_one] at h2
    exact Rat.le_trans h2 ih

def L₂ : Nat := 10^5 * 20000 * (220000 + 1440) * 2^64
def gExp : Nat := 60000 * L₂
def gain : Rat := halfPow gExp
def ε₀ : Rat := halfPow (10^39)

theorem exponent_check : gExp + gExp < 10^39 := by decide +kernel

theorem gain_bounds : 0 < gain ∧ 10*gain ≤ 1 ∧ 0 < ε₀ ∧ ε₀ ≤ gain*gain := by
  refine ⟨hp_pos _, ?_, hp_pos _, ?_⟩
  · have h := hp_anti (show 4 ≤ gExp by decide +kernel)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h (by decide +kernel : (0:Rat) ≤ 10))
      (by decide +kernel : 10 * halfPow 4 ≤ 1)
  · unfold gain ε₀
    rw [← hp_add]
    exact hp_anti (Nat.le_of_lt exponent_check)

/- 2. Arithmetic at the two size gates. Denominators are cleared. -/
theorem square_small {g : Rat} (h : 0 < g) (hs : 10*g ≤ 1) :
    0 ≤ g*g ∧ 10*(g*g) ≤ g ∧ g*g ≤ g ∧ g*g ≤ 1 := by
  have z := Rat.le_of_lt h
  have := Rat.mul_le_mul_of_nonneg_left hs z
  have := Rat.mul_nonneg z z
  grind

theorem final_polynomial {g : Rat} (h : 0 < g) (hs : 10*g ≤ 1) :
    2*(1-g)*(1+2*(g*g))*(10+g)*(10+g) ≤ 100*(2-g) := by
  obtain ⟨h2,hsmall,_,_⟩ := square_small h hs
  have h3 := Rat.mul_nonneg h2 (Rat.le_of_lt h)
  have h4 := Rat.mul_nonneg h2 h2
  have h5 := Rat.mul_nonneg h4 (Rat.le_of_lt h)
  grind

theorem large_grid {g z n : Rat} (hg : 0 < g) (hs : 10*g ≤ 1)
    (hn : 0 < n) (hz : 0 ≤ z) (hi : n*z = 1) (gate : 1 ≤ n*(g*g)) :
    z*z*z*z ≤ g*g := by
  have hu := (square_small hg hs).2.2.2
  have hz2 : z ≤ g*g := Rat.le_of_mul_le_mul_left (by grind) hn
  have hz1 : z ≤ 1 := Rat.le_trans hz2 hu
  have ha := Rat.mul_le_mul_of_nonneg_left hz1 hz
  have hb := Rat.mul_le_mul_of_nonneg_left hz1 (Rat.mul_nonneg hz hz)
  have hc := Rat.mul_le_mul_of_nonneg_left hz1 (Rat.mul_nonneg (Rat.mul_nonneg hz hz) hz)
  grind

theorem ratio_large {g e o b x p c z n : Rat}
    (hg : 0 < g) (hs : 10*g ≤ 1) (he : e ≤ g*g) (ho : 0 ≤ o)
    (hn : 0 < n) (hz : 0 ≤ z) (hi : n*z = 1) (gate : 1 ≤ n*(g*g))
    (hb : 10*b ≤ (10+g)*o) (hx : 10*x ≤ (10+g)*b) (hx0 : 0 ≤ x)
    (hp : p ≤ 2*(1+2*(z*z*z*z))*x) (hc : c ≤ (1-g)*p) :
    c ≤ (2-e)*o := by
  have h1 := Rat.mul_le_mul_of_nonneg_right (large_grid hg hs hn hz hi gate) hx0
  have h2 := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ 10+g by grind)
  have h3 : 100*x ≤ (10+g)*(10+g)*o := by grind
  have h4 : p ≤ 2*(1+2*(g*g))*x := by grind
  obtain ⟨h5,_,h6,_⟩ := square_small hg hs
  have h7 := Rat.mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*(1+2*(g*g)) by grind)
  have h8 : 100*p ≤ 2*(1+2*(g*g))*(10+g)*(10+g)*o := by grind
  have h9 := Rat.mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1-g by grind)
  have h10 := Rat.mul_le_mul_of_nonneg_right (final_polynomial hg hs) ho
  have h11 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans he h6) ho
  grind

theorem ratio_small {g e o a n t : Rat}
    (he : e ≤ g*g) (ho : 0 ≤ o) (ht : 0 < t) (htn : t ≤ n)
    (gate : n*(g*g) < 1) (gw : t*a ≤ (2*t-2)*o) :
    a ≤ (2-e)*o := by
  have hsq : 0 ≤ g*g := by
    rcases (Rat.le_total : 0 ≤ g ∨ g ≤ 0) with h | h
    · exact Rat.mul_nonneg h h
    · have hh : 0 ≤ -g := by grind
      have := Rat.mul_nonneg hh hh
      grind
  have ha := Rat.mul_le_mul_of_nonneg_right htn hsq
  have hb := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt ht)
  have hc : t*e ≤ 2 := by grind
  have hd := Rat.mul_le_mul_of_nonneg_right hc ho
  exact Rat.le_of_mul_le_mul_left (by grind) ht

/- 3. Section 16. All monetary tolerances here are rounded *outwards*
to a common unit W / 10^6. No result of the averaging is an input. -/

structure Prices where
  W : Rat
  W₀ : Rat
  D : Rat
  B : Rat
  Bu : Rat
  F : Rat
  J : Rat
  pre : Rat
  H : Rat
  Y : Rat
  σ : Rat
  A : Rat
  outside : List Rat
  mean : Rat
  binary : Rat
  regional : Rat
  credit : Rat
  exceptions : Rat
  served : Rat
  other : Rat
  rootZero : Rat

namespace Prices
variable (t : Prices)

/-- Input to the tree-fixing calculation. σ bounds -D/W, A multiplies B/u. -/
structure TreeBounds : Prop where
  positive : 0 < t.W
  nearLo : 999999*t.W ≤ 1000000*t.W₀
  nearHi : 1000000*t.W₀ ≤ 1000001*t.W
  incumbent : 1000000*t.F ≤ 1000001*t.W
  prePos : 0 ≤ t.pre
  timePos : 0 ≤ t.H
  startup : 1000000*(t.pre+t.H) ≤ t.W
  gap : t.B = t.pre + t.W₀ + t.J - t.F
  gapPos : 0 ≤ t.B
  rescale : t.B ≤ t.Bu
  scalePos : 0 ≤ t.σ
  multiplier : 1000000*(t.σ+1) ≤ t.A
  lower : -t.D ≤ t.σ*t.W
  potential : 1000000*(t.D+t.A*t.Bu) ≤ t.W+800*t.W₀

/-- The disjoint accounting and the individual rows of the price table. -/
structure Table : Prop where
  size : t.outside.length = 64
  average : t.outside.sum = 64*t.mean
  cover : t.W₀ ≤ t.D+t.binary+t.regional+t.credit+t.exceptions+t.served+
      t.other+t.rootZero+(t.W₀-t.mean)
  binary : 1000000*(64*t.binary-13*t.W₀) ≤ 64*t.W
  regional : 1000000*(128*t.regional-t.W₀) ≤ 128*600*t.W
  credit : t.credit ≤ t.Bu
  exceptions : 1000000*t.exceptions ≤ t.W
  served : 1000000*t.served ≤ t.W
  other : 1000000*(100*t.other-51*t.mean) ≤ 100*t.W
  rootZero : t.rootZero ≤ t.B

theorem tree_control (h : t.TreeBounds) :
    1000*t.D ≤ t.W₀ ∧ 1000000*t.Bu ≤ t.W ∧ 1000000*t.J ≤ 3*t.W := by
  cases h with
  | mk hw hlo hhi hf hp ht hi he hb hr hs ha hd hpot =>
    have bu0 : 0 ≤ t.Bu := by grind
    have a0 : 0 < t.A := by grind
    have au := Rat.mul_nonneg (Rat.le_of_lt a0) bu0
    have aW := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hw)
    have hmul : t.A*(1000000*t.Bu) ≤ t.A*t.W := by grind
    have small := Rat.le_of_mul_le_mul_left hmul a0
    grind

theorem mean_price (h : t.TreeBounds) (p : t.Table) : 100*t.mean < 44*t.W := by
  obtain ⟨hd,hb,_⟩ := t.tree_control h
  have hgap := h.rescale
  have hw := h.positive
  have hu := h.nearHi
  cases p
  have hsum : 39200*t.mean ≤ 16955*t.W₀ + 80*t.W := by grind
  grind

theorem sum_lower (xs : List Rat) (w : Rat)
    (h : ∀ x ∈ xs, 44*w ≤ 100*x) :
    (xs.length : Rat)*(44*w) ≤ 100*xs.sum := by
  induction xs with
  | nil => simp; exact Rat.le_refl
  | cons a xs ih =>
    have ha := h a (by simp)
    have hxs := ih (fun x hx => h x (by simp [hx]))
    rw [List.sum_cons, List.length_cons, Rat.natCast_add]
    grind

theorem escape (h : t.TreeBounds) (p : t.Table) :
    ∃ x ∈ t.outside, 100*x < 44*t.W := by
  have hh := t.mean_price h p
  apply Classical.byContradiction
  intro no
  have lower : ∀ x ∈ t.outside, 44*t.W ≤ 100*x := by
    intro x hx
    have hhx : ¬100*x < 44*t.W := fun bad => no ⟨x,hx,bad⟩
    grind
  have hsum := sum_lower t.outside t.W lower
  rw [p.size, p.average] at hsum
  grind

/-- The comparison set need not itself be feasible. -/
theorem cheap (h : t.TreeBounds) (p : t.Table)
    (comparison : ∀ x ∈ t.outside, t.Y ≤ x+t.J+t.pre+2*t.H) :
    100*t.Y < 45*t.W := by
  obtain ⟨x,hx,hcost⟩ := t.escape h p
  have bound := comparison x hx
  have j := (t.tree_control h).2.2
  have hi := h.startup
  have hp := h.prePos
  have hw := h.positive
  grind

end Prices

/- 4. Local accounting, near equality and reverse contraction.
The tree inputs and the comparisons are separate proof obligations.
They are needed only on the near-equality branch. -/
structure Local where
  K : Rat
  C : Rat
  K₀ : Rat
  Y : Rat
  D : Rat
  E : Rat
  S : Rat
  r : Rat
  lam : Rat
  prices : Prices

namespace Local
variable (s : Local) (g : Rat)

structure Accounting : Prop where
  nonneg : 0 ≤ s.C
  defaultCost : s.C ≤ s.K₀
  base : s.K₀ = 2*s.Y-2*s.D
  duration : 0 ≤ s.D
  excess : 0 ≤ s.E
  slack : 0 ≤ s.S
  cut : s.r ≤ 2-s.lam
  Lampos : 0 < s.lam
  Lamsize : 11000*s.lam ≤ 1
  scaling : g = s.lam^6
  identity : 2*(s.K-s.C) = 2*(2-s.r)*s.D + 2*(s.E+s.S) + (2-s.r)*(s.K₀-s.C)

structure Near : Prop where
  positive : 0 < s.Y
  upper : s.K ≤ 3*s.Y
  smallD : s.lam*s.D ≤ 3*g*s.Y
  smallSlack : s.E+s.S ≤ 3*g*s.Y
  smallGap : s.lam*(s.K₀-s.C) ≤ 6*g*s.Y
  smallCost : s.lam*(2*s.Y-s.C) ≤ 12*g*s.Y

theorem charges (a : s.Accounting g) :
    s.C ≤ s.K ∧ 2*s.lam*s.D+2*(s.E+s.S)+s.lam*(s.K₀-s.C) ≤ 2*(s.K-s.C) ∧
    0 ≤ s.lam*s.D ∧ 0 ≤ s.lam*(s.K₀-s.C) := by
  have hd := a.duration
  have hsl := a.slack
  have he := a.excess
  have hgap : 0 ≤ s.K₀-s.C := by have := a.defaultCost; grind
  have hLam := Rat.le_of_lt a.Lampos
  have hc : s.lam ≤ 2-s.r := by have := a.cut; grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hc hd
  have h2 := Rat.mul_le_mul_of_nonneg_right hc hgap
  have h3 := Rat.mul_nonneg hLam hd
  have h4 := Rat.mul_nonneg hLam hgap
  have hid := a.identity
  grind

theorem near_equality (a : s.Accounting g) (hg : 0 < g) (hs : 10*g ≤ 1)
    (fail : s.K-s.C < g*s.K) : s.Near g := by
  obtain ⟨hle,hid,hD,hG⟩ := s.charges g a
  have hc := a.nonneg
  have hd := a.duration
  have h0 := a.defaultCost
  have hb := a.base
  have hK : 0 ≤ s.K := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hs hK
  have h2 : s.K ≤ 3*s.Y := by grind
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt hg)
  have h4 := a.excess
  have h5 := a.slack
  have h6 : s.lam*(2*s.Y-s.C) = s.lam*(s.K₀-s.C)+2*s.lam*s.D := by
    rw [hb]
    grind
  constructor <;> grind

/-- The unformalized combinatorial interfaces that feed the numeric argument.
Each is conditional, so no assumption of the existence of a failed run is made. -/
structure Construction : Prop where
  accounting : s.Accounting g
  strip : s.Near g → 0 ≤ s.prices.Y ∧ s.prices.W ≤ (2+110*s.lam)*s.prices.Y
  tree : s.Near g → s.prices.TreeBounds
  exchanges : s.Near g → s.prices.Table
  growth : s.Near g → ∀ x ∈ s.prices.outside,
    s.prices.Y ≤ x+s.prices.J+s.prices.pre+2*s.prices.H

theorem local_bound (h : s.Construction g) (hg : 0 < g) (hs : 10*g ≤ 1) :
    0 ≤ s.K ∧ s.C ≤ (1-g)*s.K := by
  have a := h.accounting
  have h0 := Rat.le_trans a.nonneg (s.charges g a).1
  refine ⟨h0, ?_⟩
  apply Classical.byContradiction
  intro bad
  have near := s.near_equality g a hg hs (by grind)
  obtain ⟨hy,hw⟩ := h.strip near
  have low := s.prices.cheap (h.tree near) (h.exchanges near) (h.growth near)
  have high := Rat.mul_le_mul_of_nonneg_right a.Lamsize hy
  grind
end Local

/-- For two or more requests the premium is paid at least twice.
For fewer requests the best internal candidate is used. -/
inductive Purchase (s : Local) (inside paid : Rat) : Prop where
  | few (cheap : inside ≤ s.C) (positive : 0 ≤ paid)
  | many (base q : Rat) (count : 2 ≤ q)
      (cost : inside ≤ s.K₀+base) (premium : 2*paid = 2*base+q*(s.K₀-s.C))

theorem purchase_bound {s : Local} {inside paid : Rat}
    (h : Purchase s inside paid) (hc : s.C ≤ s.K₀) : inside ≤ s.C+paid := by
  cases h with
  | few => grind
  | many base q count cost premium =>
    have := Rat.mul_le_mul_of_nonneg_right count (show 0 ≤ s.K₀-s.C by grind)
    grind

/-- Potential and cost at the two ends of a finite expansion chain.
The cost after recursion includes the surcharge paid on used edges. -/
inductive Expansion (g : Rat) : Rat → Rat → Prop where
  | done (p : Rat) (nonneg : 0 ≤ p) : Expansion g p 0
  | step (p next cost outer inside paid : Rat) (s : Local)
      (drop : s.K = p-next) (data : s.Construction g)
      (child : Expansion g next outer) (bill : Purchase s inside paid)
      (merge : cost ≤ outer-paid+inside) : Expansion g p cost

theorem telescope {g p cost : Rat} (hg : 0 < g) (hs : 10*g ≤ 1)
    (trace : Expansion g p cost) : cost ≤ (1-g)*p := by
  induction trace with
  | done p h => exact Rat.mul_nonneg (by grind) h
  | step p next cost outer inside paid s drop data child bill merge ih =>
    have h₁ := (s.local_bound g data hg hs).2
    have h₂ := purchase_bound bill data.accounting.defaultCost
    rw [drop] at h₁
    grind

/- 5. Violations, projection and the exact finite iteration limit. -/
def margin (g : Rat) : Rat := g / (10+g)

theorem margin_spec {g : Rat} (hg : 0 < g) :
    0 < margin g ∧ margin g*(10+g) = g := by
  have h : 0 < 10+g := by grind
  have he : margin g*(10+g) = g := Rat.div_mul_cancel (by grind)
  exact ⟨Rat.lt_of_mul_lt_mul_right (by grind) (Rat.le_of_lt h), he⟩

theorem capped_margin {g av capped part : Rat} {sat rhs : Nat}
    (hg : 0 < g) (hcap : capped ≤ (sat : Rat)) (hpart : 0 ≤ part)
    (hsplit : av = capped+part)
    (viol : 10*(sat:Rat)+(10+g)*part < 10*(rhs:Rat)) :
    av + margin g ≤ (rhs:Rat) := by
  have hp := Rat.mul_nonneg (show 0 ≤ 10+g by grind) hpart
  have hlt : sat < rhs := Rat.natCast_lt_natCast.mp (by grind)
  have hgap := Rat.natCast_le_natCast.mpr (show sat+1 ≤ rhs from hlt)
  rw [Rat.natCast_add] at hgap
  have h1 := Rat.mul_le_mul_of_nonneg_left
    (show (1:Rat) ≤ (rhs:Rat)-(sat:Rat) by grind) (Rat.le_of_lt hg)
  have h2 := Rat.mul_le_mul_of_nonneg_right hcap (show 0 ≤ 10+g by grind)
  have he := (margin_spec hg).2
  rw [hsplit]
  exact Rat.le_of_mul_le_mul_right (by grind) (show 0 < 10+g by grind)

def normSq : List Rat → Rat
  | [] => 0
  | a :: xs => a*a + normSq xs

theorem row_norm (xs : List Rat) (h : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ 4) :
    normSq xs ≤ 16*(xs.length:Rat) := by
  induction xs with
  | nil => simp [normSq]; exact Rat.le_refl
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := h a (by simp)
    have h2 := Rat.mul_le_mul_of_nonneg_left hb ha
    have h3 := ih (fun x hx => h x (by simp [hx]))
    rw [normSq, List.length_cons, Rat.natCast_add]
    grind

/-- Input from a single separating row and the Euclidean projection theorem.
'valid' is evaluated at a feasible integral comparator in this budget. -/
structure Rejection (g m before after : Rat) where
  row : List Rat
  dim : (row.length : Rat) = m
  coeff : ∀ a ∈ row, 0 ≤ a ∧ a ≤ 4
  sat : Nat
  rhs : Nat
  capped : Rat
  part : Rat
  optimumDot : Rat
  step : Rat
  capBound : capped ≤ (sat:Rat)
  uncapped : 0 ≤ part
  violation : 10*(sat:Rat)+(10+g)*part < 10*(rhs:Rat)
  valid : (rhs:Rat) ≤ optimumDot
  stepSize : 16*m*step = margin g
  projection : after ≤ before - 2*step*(optimumDot-(capped+part)) + step*step*normSq row

theorem progress {g m before after : Rat} (hg : 0 < g) (hm : 0 < m)
    (r : Rejection g m before after) :
    16*m*after + margin g*margin g ≤ 16*m*before := by
  have h0 := (margin_spec hg).1
  have hs := r.stepSize
  have h16 : 0 < 16*m := by grind
  have hstep : 0 < r.step := Rat.lt_of_mul_lt_mul_left (by grind) (Rat.le_of_lt h16)
  have h1 := capped_margin hg r.capBound r.uncapped rfl r.violation
  have h2 := r.valid
  have drift : margin g ≤ r.optimumDot-(r.capped+r.part) := by grind
  have pay := Rat.mul_le_mul_of_nonneg_left drift (Rat.le_of_lt hstep)
  have hn := row_norm r.row r.coeff
  rw [r.dim] at hn
  have charge := Rat.mul_le_mul_of_nonneg_left hn
    (Rat.mul_nonneg (Rat.le_of_lt hstep) (Rat.le_of_lt hstep))
  have hp := r.projection
  have eq : r.step*r.step*(16*m) = r.step*margin g := by rw [← hs]; grind
  have hdiff : after + r.step*margin g ≤ before := by grind
  have final := Rat.mul_le_mul_of_nonneg_left hdiff (Rat.le_of_lt h16)
  have eq2 : 16*m*(r.step*margin g) = margin g*margin g := by rw [← Rat.mul_assoc, hs]
  grind

def queryLimit (g m : Rat) : Nat :=
  (16*m*m/(margin g*margin g)).floor.toNat + 1

theorem limit_strict {g m : Rat} (hg : 0 < g) :
    16*m*m < (queryLimit g m:Rat)*(margin g*margin g) := by
  have hd := (margin_spec hg).1
  have hd2 := Rat.mul_pos hd hd
  apply (Rat.div_lt_iff hd2).mp
  let q := 16*m*m/(margin g*margin g)
  have hf := Rat.lt_floor_add_one q
  have hu : q.floor+1 ≤ ((q.floor.toNat+1 : Nat):Int) := by omega
  have hb := Rat.intCast_le_intCast.mpr hu
  rw [Rat.intCast_natCast] at hb
  change q < ((q.floor.toNat+1 : Nat):Rat)
  grind

/- 6. The geometric budget list, including the final truncation.
Repeating the endpoint after it is reached is harmless. -/
def budget (g a : Rat) : Nat → Rat
  | 0 => a/2
  | i+1 =>
    let u := (10+g)*budget g a i/10
    if a ≤ u then a else u

theorem budget_start (g a : Rat) : 2*budget g a 0 = a := by
  rw [budget, Rat.mul_comm, Rat.div_mul_cancel (by decide +kernel : (2:Rat) ≠ 0)]

theorem budget_step (g a : Rat) (i : Nat) :
    (budget g a (i+1) = a ∧ 10*a ≤ (10+g)*budget g a i) ∨
    10*budget g a (i+1) = (10+g)*budget g a i := by
  have he : (10+g)*budget g a i/10*10 = (10+g)*budget g a i :=
    Rat.div_mul_cancel (by decide +kernel : (10:Rat) ≠ 0)
  rw [budget]
  split <;> grind

theorem budget_cross {g a o : Rat} (hg : 0 < g) (ha : 0 ≤ a)
    (start : a ≤ 2*o) (finish : o ≤ a) (k : Nat) :
    (∃ i, i ≤ k ∧ o ≤ budget g a i ∧ 10*budget g a i ≤ (10+g)*o) ∨
    (budget g a k < o ∧ (10+(k:Rat)*g)*a ≤ 20*budget g a k) := by
  induction k with
  | zero =>
    have init := budget_start g a
    have hgo := Rat.mul_nonneg (Rat.le_of_lt hg) (show 0 ≤ o by grind)
    by_cases h : o ≤ budget g a 0
    · exact .inl ⟨0,Nat.le_refl _,h,by grind⟩
    · right
      grind
  | succ k ih =>
    rcases ih with ⟨i,hi,hb,hc⟩ | ⟨hlt,hl⟩
    · exact .inl ⟨i,Nat.le.step hi,hb,hc⟩
    · have hstep := budget_step g a k
      have hupper := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hlt)
        (show 0 ≤ 10+g by grind)
      by_cases h : o ≤ budget g a (k+1)
      · exact .inl ⟨k+1,Nat.le_refl _,h,by grind⟩
      · right
        have hi := Rat.mul_nonneg (Rat.mul_nonneg
          (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt hg)) ha
        have hhalf : a ≤ 2*budget g a k := by grind
        have hprod := Rat.mul_le_mul_of_nonneg_left hhalf (Rat.le_of_lt hg)
        rw [Rat.natCast_add]
        grind

theorem covered_budget {g a o : Rat} {N : Nat} (hg : 0 < g) (hs : 10*g ≤ 1)
    (ha : 0 ≤ a) (start : a ≤ 2*o) (finish : o ≤ a)
    (gate : 1 ≤ (N:Rat)*(g*g)) :
    ∃ i, i ≤ 10*N ∧ o ≤ budget g a i ∧ 10*budget g a i ≤ (10+g)*o := by
  rcases budget_cross hg ha start finish (10*N) with found | ⟨hlt,hl⟩
  · exact found
  · have hs2 := (square_small hg hs).2.2.1
    have hn := Rat.mul_le_mul_of_nonneg_left hs2 (Rat.natCast_nonneg (a := N))
    have hr : 20 ≤ 10+((10*N:Nat):Rat)*g := by rw [Rat.natCast_mul]; grind
    have hh := Rat.mul_le_mul_of_nonneg_right hr ha
    grind

/- 7. The finite graph problem. A selected edge in a forest is a bridge,
certified by a cut that it alone crosses. The comparator may have cycles. -/
structure Instance where
  n : Nat
  m : Nat
  left : Fin m → Fin n
  right : Fin m → Fin n
  price : Fin m → Rat
  nonneg : ∀ e, 0 ≤ price e
  f : (Fin n → Bool) → Bool
  full : f (fun _ => true) = false
  symmetry : ∀ S, f (fun v => !(S v)) = f S
  unionZero : ∀ S T, (∀ v, S v = true → T v = false) →
    f S = false → f T = false → f (fun v => S v || T v) = false

namespace Instance
variable (I : Instance)
abbrev Edges := Fin I.m → Bool
abbrev Cut := Fin I.n → Bool
def crosses (e : Fin I.m) (S : I.Cut) : Prop := S (I.left e) ≠ S (I.right e)
def feasible (F : I.Edges) : Prop :=
  ∀ S, I.f S = true → ∃ e, F e = true ∧ I.crosses e S
def acyclic (F : I.Edges) : Prop :=
  ∀ e, F e = true → ∃ S, I.crosses e S ∧
    ∀ e', F e' = true → I.crosses e' S → e' = e
def cost (F : I.Edges) : Rat :=
  ((List.finRange I.m).map (fun e => if F e then I.price e else 0)).sum

structure Forest where
  edges : I.Edges
  covers : I.feasible edges
  tree : I.acyclic edges

def Forest.value {G : Instance} (F : G.Forest) : Rat := G.cost F.edges
def N : Nat := I.n+I.m+2
def terminals : Nat :=
  ((List.finRange I.n).filter (fun v => I.f (fun w => w == v))).length

theorem t_le : (I.terminals : Rat) ≤ (I.N : Rat) := by
  apply Rat.natCast_le_natCast.mpr
  unfold terminals N
  apply Nat.le_trans (List.length_filter_le _ _)
  rw [List.length_finRange]
  omega

theorem size_pos : 0 < (I.N:Rat) := Rat.natCast_pos.mpr (by unfold N; omega)

theorem cost_nonneg (F : I.Edges) : 0 ≤ I.cost F := by
  unfold cost
  generalize List.finRange I.m = xs
  induction xs with
  | nil => simp; exact Rat.le_refl
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons]
    have := I.nonneg a
    split <;> grind

theorem pos_edges {F : I.Edges} (h : 0 < I.cost F) : 0 < (I.m : Rat) := by
  apply Rat.natCast_pos.mpr
  by_cases hm : I.m = 0
  · have empty : List.finRange I.m = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_finRange, hm])
    unfold cost at h
    rw [empty, List.map_nil, List.sum_nil] at h
    grind
  · omega

theorem feasible_iff_full :
    (∃ F, I.feasible F) ↔ I.feasible (fun _ => true) := by
  constructor
  · rintro ⟨F,hF⟩ S hS
    obtain ⟨e,_,he⟩ := hF S hS
    exact ⟨e,rfl,he⟩
  · exact fun h => ⟨_,h⟩

/-- The proof uses a comparator only in the analysis, never in the selection rule. -/
def better (a : I.Forest) (f : Option I.Forest) : I.Forest :=
  match f with
  | none => a
  | some b => if b.value < a.value then b else a

def best (seed : I.Forest) (trial : Nat → Option I.Forest) : Nat → I.Forest
  | 0 => I.better seed (trial 0)
  | i+1 => I.better (best seed trial i) (trial (i+1))

theorem better_left (a : I.Forest) (f : Option I.Forest) :
    (I.better a f).value ≤ a.value := by
  cases f with
  | none => exact Rat.le_refl
  | some b => unfold better; split <;> grind

theorem better_right (a b : I.Forest) : (I.better a (some b)).value ≤ b.value := by
  unfold better
  split <;> grind

theorem best_bounds (seed : I.Forest) (trial : Nat → Option I.Forest) (k : Nat) :
    (I.best seed trial k).value ≤ seed.value ∧
    ∀ i, i ≤ k → ∀ F, trial i = some F → (I.best seed trial k).value ≤ F.value := by
  induction k with
  | zero =>
    rw [best]
    refine ⟨I.better_left _ _, ?_⟩
    intro i hi F hf
    obtain rfl : i = 0 := by omega
    rw [hf]
    exact I.better_right _ _
  | succ k ih =>
    rw [best]
    have h := I.better_left (I.best seed trial k) (trial (k+1))
    refine ⟨Rat.le_trans h ih.1, ?_⟩
    intro i hi F hf
    by_cases he : i = k+1
    · subst i
      rw [hf]
      exact I.better_right _ _
    · exact Rat.le_trans h (ih.2 i (by omega) F hf)

/- 8. A trace records observable outcomes at one budget. It consumes one
query at each rejection. A successful query supplies an expansion chain. -/
inductive Trial (g z b : Rat) : Nat → Rat → Option I.Forest → Prop where
  | exhausted (d : Rat) (nonneg : 0 ≤ d) : Trial g z b 0 d none
  | hit (k : Nat) (d x p : Rat) (F : I.Forest)
      (xpos : 0 ≤ x) (enlargement : 10*x ≤ (10+g)*b)
      (grid : p ≤ 2*(1+2*(z*z*z*z))*x)
      (expansion : Expansion g p F.value) : Trial g z b (k+1) d (some F)
  | reject (k : Nat) (d d' : Rat) (answer : Option I.Forest)
      (sep : Rejection g (I.m:Rat) d d') (rest : Trial g z b k d' answer) :
      Trial g z b (k+1) d answer

def Success (g z b : Rat) (answer : Option I.Forest) : Prop :=
  ∃ (F : I.Forest) (x p : Rat), answer = some F ∧ 0 ≤ x ∧
    10*x ≤ (10+g)*b ∧ p ≤ 2*(1+2*(z*z*z*z))*x ∧ F.value ≤ (1-g)*p

theorem trial_alternative {g z b d : Rat} {k : Nat} {answer : Option I.Forest}
    (hg : 0 < g) (hs : 10*g ≤ 1) (hm : 0 < (I.m:Rat))
    (h : I.Trial g z b k d answer) :
    I.Success g z b answer ∨ (k:Rat)*(margin g*margin g) ≤ 16*(I.m:Rat)*d := by
  induction h with
  | exhausted d hd =>
    right
    have h0 := Rat.mul_nonneg (show 0 ≤ 16*(I.m:Rat) by grind) hd
    grind
  | hit k d x p F hx hcost hprice trace =>
    exact .inl ⟨F,x,p,rfl,hx,hcost,hprice,telescope hg hs trace⟩
  | reject k d d' answer sep rest ih =>
    rcases ih with found | spent
    · exact .inl found
    · right
      have hp := progress hg hm sep
      rw [Rat.natCast_add]
      grind

theorem trial_success {g z b d : Rat} {answer : Option I.Forest}
    (hg : 0 < g) (hs : 10*g ≤ 1) (hm : 0 < (I.m:Rat)) (hd : d ≤ (I.m:Rat))
    (h : I.Trial g z b (queryLimit g (I.m:Rat)) d answer) :
    I.Success g z b answer := by
  rcases I.trial_alternative hg hs hm h with found | spent
  · exact found
  · have h1 := limit_strict (m := (I.m:Rat)) hg
    have h2 := Rat.mul_le_mul_of_nonneg_left hd (show 0 ≤ 16*(I.m:Rat) by grind)
    grind

/-- An implementation gives a seed and a deterministic query routine. The
comparator is absent from both fields. Its role is confined to the proof. -/
structure Methods where
  seed : I.Forest
  attempt : Rat → Nat → Option I.Forest

variable (M : I.Methods)

def atIndex (g : Rat) (i : Nat) : Option I.Forest :=
  M.attempt (budget g M.seed.value i) (queryLimit g (I.m:Rat))

def output (g : Rat) : I.Forest :=
  if M.seed.value = 0 then M.seed
  else if (I.N:Rat)*(g*g) < 1 then M.seed
  else I.best M.seed (I.atIndex M g) (10*I.N)

/-- External Goemans--Williamson guarantee, with the zero case separated. -/
def GW : Prop := M.seed.value = 0 ∨
  (0 < (I.terminals:Rat) ∧ ∀ F, I.feasible F →
    (I.terminals:Rat)*M.seed.value ≤ (2*(I.terminals:Rat)-2)*I.cost F)

/-- Internal obligation. A trace is needed only at a budget with a feasible
integral comparator. No returned-cost ratio or success of that trial is assumed. -/
def Traces (g : Rat) : Prop :=
  0 < M.seed.value → 1 ≤ (I.N:Rat)*(g*g) →
  ∀ i, i ≤ 10*I.N → ∀ F, I.feasible F → I.cost F ≤ budget g M.seed.value i →
  ∃ d, d ≤ (I.m:Rat) ∧
    I.Trial g (I.N:Rat)⁻¹ (budget g M.seed.value i)
      (queryLimit g (I.m:Rat)) d (I.atIndex M g i)

/- 9. The main approximation statement, first uniformly in g and ε. -/
theorem approximation {g e : Rat} (hg : 0 < g) (hs : 10*g ≤ 1)
    (he : e ≤ g*g) (gw : I.GW M) (traces : I.Traces M g)
    (F : I.Edges) (hf : I.feasible F) :
    (I.output M g).value ≤ (2-e)*I.cost F := by
  have ho := I.cost_nonneg F
  have ha : 0 ≤ M.seed.value := I.cost_nonneg M.seed.edges
  have he1 := Rat.le_trans he (square_small hg hs).2.2.2
  have hsafe : I.cost F ≤ (2-e)*I.cost F := by
    have := Rat.mul_le_mul_of_nonneg_right he1 ho
    grind
  unfold output
  split
  next hz => exact Rat.le_trans (by grind) hsafe
  next hnz =>
    have hap : 0 < M.seed.value := by grind
    rcases gw with hz | ⟨ht,hw⟩
    · contradiction
    have hgw := hw F hf
    split
    next small => exact ratio_small he ho ht I.t_le small hgw
    next large =>
      have gate : 1 ≤ (I.N:Rat)*(g*g) := by grind
      obtain ⟨hseed,hbest⟩ := I.best_bounds M.seed (I.atIndex M g) (10*I.N)
      rcases (Rat.le_total : M.seed.value ≤ I.cost F ∨ I.cost F ≤ M.seed.value) with h | h
      · exact Rat.le_trans hseed (Rat.le_trans h hsafe)
      have start : M.seed.value ≤ 2*I.cost F :=
        Rat.le_of_mul_le_mul_left (by grind) ht
      obtain ⟨i,hi,hfit,hbudget⟩ := covered_budget hg hs ha start h gate
      obtain ⟨d,hd,htest⟩ := traces hap gate i hi F hf hfit
      obtain ⟨sol,x,p,hok,hx,hcost,hgrid,hsol⟩ :=
        I.trial_success hg hs (I.pos_edges (F := M.seed.edges) hap) hd htest
      have hz := Rat.le_of_lt (Rat.inv_pos.mpr I.size_pos)
      have hiz := Rat.mul_inv_cancel (I.N:Rat) (by have := I.size_pos; grind)
      exact Rat.le_trans (hbest i hi sol hok)
        (ratio_large hg hs he ho I.size_pos hz hiz gate hbudget hcost hx hgrid hsol)

/-- Main theorem for a given realization of the graph routines. The universal
comparator is stronger than selecting one optimal solution. -/
theorem theorem1 (gw : I.GW M) (traces : I.Traces M gain) :
    I.feasible (I.output M gain).edges ∧ I.acyclic (I.output M gain).edges ∧
    ∀ F, I.feasible F → (I.output M gain).value ≤
      (2 - halfPow (10^39)) * I.cost F := by
  obtain ⟨hg,hs,_,he⟩ := gain_bounds
  exact ⟨(I.output M gain).covers, (I.output M gain).tree, I.approximation M hg hs he gw traces⟩
end Instance
end ConstrainedForest

#print axioms ConstrainedForest.Instance.theorem1

/- 10. A polynomial bound on the number of calls to the inner routine. -/
namespace ConstrainedForest

theorem margin_lower {g n : Rat} (hg : 0 < g) (hs : 10*g ≤ 1)
    (hn : 0 < n) (gate : 1 ≤ n*(g*g)) : 1 ≤ 121*n*(margin g*margin g) := by
  obtain ⟨hd,he⟩ := margin_spec hg
  have h1 := Rat.mul_le_mul_of_nonneg_left (show 10+g ≤ 11 by grind) (Rat.le_of_lt hd)
  have h2 : g ≤ 11*margin g := by grind
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt hg)
  have h4 := Rat.mul_le_mul_of_nonneg_right h2 (show 0 ≤ 11*margin g by grind)
  have h5 : g*g ≤ 121*(margin g*margin g) := by grind
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.le_of_lt hn)
  grind

theorem queries_polynomial {g : Rat} {m N : Nat}
    (hg : 0 < g) (hs : 10*g ≤ 1) (hn : 0 < (N:Rat)) (hm : m ≤ N)
    (gate : 1 ≤ (N:Rat)*(g*g)) :
    queryLimit g (m:Rat) ≤ 1936*N*N*N+1 := by
  have hd := (margin_spec hg).1
  have hd2 := Rat.mul_pos hd hd
  have h1 := margin_lower hg hs hn gate
  have h2 := Rat.natCast_le_natCast.mpr hm
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := m))
  have h4 := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hn)
  have h5 := Rat.mul_le_mul_of_nonneg_left h1
    (Rat.mul_nonneg (Rat.le_of_lt hn) (Rat.le_of_lt hn))
  let q := 16*(m:Rat)*(m:Rat)/(margin g*margin g)
  have hu : q ≤ ((1936*N*N*N:Nat):Rat) := by
    apply Rat.le_of_mul_le_mul_right _ hd2
    unfold q
    rw [Rat.div_mul_cancel (by grind : margin g*margin g ≠ 0)]
    simp only [Rat.natCast_mul, Rat.natCast_ofNat]
    grind
  have hh := Rat.le_trans (Rat.floor_le q) hu
  rw [← Rat.intCast_natCast] at hh
  have hh' := Rat.intCast_le_intCast.mp hh
  change q.floor.toNat+1 ≤ 1936*N*N*N+1
  omega

theorem call_count {g : Rat} {m N : Nat} (hg : 0 < g) (hs : 10*g ≤ 1)
    (hn : 0 < (N:Rat)) (hm : m ≤ N) (gate : 1 ≤ (N:Rat)*(g*g)) :
    (10*N+1)*queryLimit g (m:Rat) ≤ 21307*N*N*N*N := by
  have h := queries_polynomial hg hs hn hm gate
  have hn' := Rat.natCast_pos.mp hn
  have n3 : 0 < N*N*N := Nat.mul_pos (Nat.mul_pos hn' hn') hn'
  have hb : 10*N+1 ≤ 11*N := by omega
  have hq : queryLimit g (m:Rat) ≤ 1937*N*N*N := by
    have he : 1937*N*N*N = 1936*N*N*N+N*N*N := by grind
    omega
  have he : 11*N*(1937*N*N*N) = 21307*N*N*N*N := by grind
  rw [← he]
  exact Nat.mul_le_mul hb hq

end ConstrainedForest

/- The capacity grid in Section 2. This proves the cost inflation directly
from the floor formula, without a per-instance rounding-cost hypothesis. -/
namespace ConstrainedForest

def gridQ (n : Rat) : Rat := n*n*n*n*n
def fourth (z : Rat) : Rat := z*z*z*z
def gridVal (n m x : Rat) : Rat := 2*((gridQ n*x).floor:Rat)/(gridQ n-m)

theorem grid_constants {n m z : Rat} (hn : 2 ≤ n) (hm : 0 ≤ m)
    (hmn : m ≤ n) (hi : n*z = 1) :
    0 < gridQ n-m ∧ 2*gridQ n ≤ 2*(1+2*fourth z)*(gridQ n-m) := by
  have n0 : 0 < n := by grind
  have n1 := Rat.le_of_lt n0
  have h2 := Rat.mul_le_mul_of_nonneg_left hn n1
  have h3 := Rat.mul_le_mul_of_nonneg_left hn (Rat.mul_nonneg n1 n1)
  have h4 := Rat.mul_le_mul_of_nonneg_left hn (Rat.mul_nonneg (Rat.mul_nonneg n1 n1) n1)
  have h5 := Rat.mul_le_mul_of_nonneg_left hn
    (Rat.mul_nonneg (Rat.mul_nonneg n1 n1) (Rat.mul_nonneg n1 n1))
  have hq : 0 < gridQ n := by unfold gridQ; grind
  have hbig : 0 < gridQ n-m := by unfold gridQ; grind
  have hid : fourth z*gridQ n = n := by
    have he : fourth z*gridQ n = n*(n*z)*(n*z)*(n*z)*(n*z) := by
      unfold fourth gridQ
      grind
    rw [he, hi]
    simp
  have hsmall : 2*fourth z ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hq
    rw [Rat.mul_assoc, hid, Rat.one_mul]
    unfold gridQ
    grind
  have h6 := Rat.mul_le_mul_of_nonneg_right hsmall hm
  have h7 : 2*(1+2*fourth z)*(gridQ n-m) =
      2*gridQ n - 2*m + 4*(fourth z*gridQ n) - 4*fourth z*m := by grind
  rw [h7,hid]
  exact ⟨hbig,by grind⟩

theorem grid_price {n m x : Rat} (hn : 2 ≤ n) (hm : 0 ≤ m)
    (hmn : m ≤ n) (hx : 0 ≤ x) :
    gridVal n m x ≤ 2*(1+2*fourth n⁻¹)*x := by
  have h0 : 0 < n := by grind
  have hi := Rat.mul_inv_cancel n (by grind)
  obtain ⟨hd,hq⟩ := grid_constants hn hm hmn hi
  have hf := Rat.floor_le (gridQ n*x)
  have hu := Rat.mul_le_mul_of_nonneg_right hq hx
  apply Rat.le_of_mul_le_mul_right _ hd
  unfold gridVal
  rw [Rat.div_mul_cancel (by grind : gridQ n-m ≠ 0)]
  grind

def clip (g v : Rat) : Rat :=
  if (10+g)*v/10 ≤ 1 then (10+g)*v/10 else 1

theorem clip_bound {g v : Rat} (hg : 0 < g) (hv : 0 ≤ v) :
    0 ≤ clip g v ∧ 10*clip g v ≤ (10+g)*v := by
  have hx := Rat.mul_nonneg (show 0 ≤ 10+g by grind) hv
  have he : (10+g)*v/10*10 = (10+g)*v :=
    Rat.div_mul_cancel (by decide +kernel : (10:Rat) ≠ 0)
  unfold clip
  split <;> grind

namespace Instance
variable (I : Instance)
abbrev Point := Fin I.m → Rat

def weight (x : I.Point) : Rat := ((List.finRange I.m).map (fun e => I.price e*x e)).sum

def clipped (g : Rat) (v : I.Point) : I.Point := fun e => clip g (v e)

def capacity (g : Rat) (v : I.Point) : I.Point :=
  fun e => gridVal (I.N:Rat) (I.m:Rat) (I.clipped g v e)

theorem grid_costs {g b : Rat} {v : I.Point} (hg : 0 < g)
    (hv : ∀ e, 0 ≤ v e) (hb : I.weight v ≤ b) :
    0 ≤ I.weight (I.clipped g v) ∧
    10*I.weight (I.clipped g v) ≤ (10+g)*b ∧
    I.weight (I.capacity g v) ≤ 2*(1+2*fourth (I.N:Rat)⁻¹)*I.weight (I.clipped g v) := by
  have hu := Rat.mul_le_mul_of_nonneg_left hb (show 0 ≤ 10+g by grind)
  suffices 0 ≤ I.weight (I.clipped g v) ∧
      10*I.weight (I.clipped g v) ≤ (10+g)*I.weight v ∧
      I.weight (I.capacity g v) ≤ 2*(1+2*fourth (I.N:Rat)⁻¹)*I.weight (I.clipped g v)
    from ⟨this.1,Rat.le_trans this.2.1 hu,this.2.2⟩
  have hn : (2:Rat) ≤ (I.N:Rat) := by
    exact Rat.natCast_le_natCast.mpr (show 2 ≤ I.N by unfold N; omega)
  have hm : (I.m:Rat) ≤ (I.N:Rat) := Rat.natCast_le_natCast.mpr (by unfold N; omega)
  unfold weight
  generalize List.finRange I.m = xs
  induction xs with
  | nil => simp; grind
  | cons e xs ih =>
    have he := I.nonneg e
    obtain ⟨hx,hclip⟩ := clip_bound hg (hv e)
    have hp := grid_price hn Rat.natCast_nonneg hm hx
    have h0 := Rat.mul_nonneg he hx
    have h1 := Rat.mul_le_mul_of_nonneg_left hclip he
    have h2 := Rat.mul_le_mul_of_nonneg_left hp he
    simp only [List.map_cons, List.sum_cons]
    simp only [capacity,clipped] at ih ⊢
    grind

end Instance
end ConstrainedForest

/- 11. Derive the trace interface from single-call contracts. The control
flow has no access to an optimum, a lower bound, or a comparison vector. -/
namespace ConstrainedForest.Instance

structure Routine (I : Instance) where
  seed : I.Forest
  State : Type
  start : Rat → State
  step : Rat → State → Sum I.Forest State

namespace Routine
variable {I : Instance} (R : I.Routine)

/-- The counter charges exactly one call for a hit and for each rejection. -/
def run (b : Rat) : Nat → R.State → Option I.Forest × Nat
  | 0, _ => (none, 0)
  | k+1, s =>
    match R.step b s with
    | .inl F => (some F, 1)
    | .inr t =>
      let tail := run b k t
      (tail.1, tail.2+1)

def methods : I.Methods :=
  ⟨R.seed, fun b k => (R.run b k (R.start b)).1⟩

theorem run_calls (b : Rat) (k : Nat) (s : R.State) : (R.run b k s).2 ≤ k := by
  induction k generalizing s with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [run]
    split
    · simp
    · exact Nat.succ_le_succ (ih _)

/-- An interpretation of the states for the proof only. -/
structure Analysis where
  inside : Rat → R.State → Prop
  dist : R.State → I.Edges → Rat
  point : R.State → I.Point

/-- Precisely the obligations at the graph/geometry boundary.
There is no assumption of success within a fixed number of steps. -/
structure StepSpec (A : R.Analysis) (g : Rat) : Prop where
  init : ∀ b F, I.feasible F → I.cost F ≤ b →
    A.inside b (R.start b) ∧ A.dist (R.start b) F ≤ (I.m:Rat)
  distance : ∀ b s F, A.inside b s → I.feasible F → I.cost F ≤ b → 0 ≤ A.dist s F
  inBudget : ∀ b s, A.inside b s →
    (∀ e, 0 ≤ A.point s e) ∧ I.weight (A.point s) ≤ b
  found : ∀ b s H, 1 ≤ (I.N:Rat)*(g*g) → A.inside b s → R.step b s = .inl H →
    Expansion g (I.weight (I.capacity g (A.point s))) H.value
  next : ∀ b s t F, 1 ≤ (I.N:Rat)*(g*g) → A.inside b s →
    I.feasible F → I.cost F ≤ b → R.step b s = .inr t →
    A.inside b t ∧ Nonempty (Rejection g (I.m:Rat) (A.dist s F) (A.dist t F))

theorem run_trace {A : R.Analysis} {g : Rat} (spec : R.StepSpec A g)
    (hg : 0 < g) (gate : 1 ≤ (I.N:Rat)*(g*g)) (b : Rat) (F : I.Edges)
    (hf : I.feasible F) (fit : I.cost F ≤ b) (k : Nat) (s : R.State) (ok : A.inside b s) :
    I.Trial g (I.N:Rat)⁻¹ b k (A.dist s F) (R.run b k s).1 := by
  induction k generalizing s with
  | zero => exact .exhausted _ (spec.distance b s F ok hf fit)
  | succ k ih =>
    cases hs : R.step b s with
    | inl H =>
      have ex := spec.found b s H gate ok hs
      obtain ⟨hv,hb⟩ := spec.inBudget b s ok
      obtain ⟨hx,hc,hp⟩ := I.grid_costs hg hv hb
      rw [run, hs]
      exact .hit k _ _ _ H hx hc hp ex
    | inr t =>
      obtain ⟨ht,⟨r⟩⟩ := spec.next b s t F gate ok hf fit hs
      rw [run, hs]
      exact .reject k _ _ _ r (ih t ht)

theorem traces {A : R.Analysis} {g : Rat} (hg : 0 < g) (spec : R.StepSpec A g) :
    I.Traces R.methods g := by
  intro _ gate i _ F hf fit
  let b := budget g R.methods.seed.value i
  obtain ⟨hi,hd⟩ := spec.init b F hf fit
  exact ⟨_,hd,R.run_trace spec hg gate b F hf fit _ _ hi⟩

def callsAt (g : Rat) (i : Nat) : Nat :=
  let b := budget g R.seed.value i
  (R.run b (queryLimit g (I.m:Rat)) (R.start b)).2

def sumCalls (g : Rat) : Nat → Nat
  | 0 => 0
  | k+1 => sumCalls g k + R.callsAt g k

theorem sum_bound (g : Rat) (k : Nat) :
    R.sumCalls g k ≤ k*queryLimit g (I.m:Rat) := by
  induction k with
  | zero => simp [sumCalls]
  | succ k ih =>
    rw [sumCalls, Nat.succ_mul]
    apply Nat.add_le_add ih
    exact R.run_calls _ _ _

def calls (g : Rat) : Nat :=
  if R.seed.value = 0 then 0
  else if (I.N:Rat)*(g*g) < 1 then 0 else R.sumCalls g (10*I.N+1)

theorem total_calls {g : Rat} (hg : 0 < g) (hs : 10*g ≤ 1) :
    R.calls g ≤ 21307*I.N*I.N*I.N*I.N := by
  unfold calls
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · have gate : 1 ≤ (I.N:Rat)*(g*g) := by grind
      exact Nat.le_trans (R.sum_bound g _) (call_count hg hs I.size_pos (by unfold N; omega) gate)

/-- Final interface. The last conjunct counts calls to the supplied routine.
The internal bit cost of a call is a separate implementation obligation. -/
theorem main {A : R.Analysis} (gw : I.GW R.methods) (spec : R.StepSpec A gain) :
    I.feasible (I.output R.methods gain).edges ∧
    I.acyclic (I.output R.methods gain).edges ∧
    (∀ F, I.feasible F → (I.output R.methods gain).value ≤
      (2 - (1/2:Rat)^(10^39:Nat))*I.cost F) ∧
    R.calls gain ≤ 21307*I.N*I.N*I.N*I.N := by
  obtain ⟨h1,h2,h3⟩ := I.theorem1 R.methods gw (R.traces gain_bounds.1 spec)
  exact ⟨h1,h2,h3,R.total_calls gain_bounds.1 gain_bounds.2.1⟩

end Routine
end ConstrainedForest.Instance

#print axioms ConstrainedForest.Instance.Routine.main
