import ExpansionGraph
/-! Exact equality between weighted cost lost at contraction and the
local budget. Only selected boundary edges are charged in reverse. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)
def chargeOn (U : I.Cut) (b : I.Point) (e : Fin I.m) : Rat :=
  if I.cutBit U e then b e else 0
def nextPrice (U : I.Cut) (b : I.Point) (e : Fin I.m) : Rat :=
  (if I.inner U e then 0 else I.price e) + I.chargeOn U b e

theorem nextPrice_nonneg {U : I.Cut} {b : I.Point}
    (hb : ∀ e, I.cutBit U e = true → 0 ≤ b e) (e : Fin I.m) :
    0 ≤ I.nextPrice U b e := by
  have h : 0 ≤ I.chargeOn U b e := by
    unfold chargeOn
    split
    · exact hb e ‹_›
    · exact Rat.le_refl
  unfold nextPrice
  have := I.nonneg e
  split <;> grind

def contract (U : I.Cut) (a : Fin I.n) (b : I.Point)
    (hb : ∀ e, I.cutBit U e = true → 0 ≤ b e) :=
  I.quotient (I.squash U a) (I.nextPrice U b) (I.nextPrice_nonneg hb)

def internalCost (U : I.Cut) (y : I.Point) :=
  rs (List.finRange I.m) (fun e => if I.inner U e then I.price e*y e else 0)
def boundary (U : I.Cut) (y b : I.Point) :=
  rs (List.finRange I.m) (fun e => I.chargeOn U b e*y e)
def boundaryMass (U : I.Cut) (y : I.Point) :=
  I.boundary U y (fun _ => 1)
def dropCost (U : I.Cut) (y b : I.Point) := I.internalCost U y - I.boundary U y b

theorem actual_drop (U : I.Cut) (a : Fin I.n) (y b : I.Point)
    (hb : ∀ e, I.cutBit U e = true → 0 ≤ b e) :
    I.dropCost U y b = I.weight y - (I.contract U a b hb).weight y := by
  unfold dropCost internalCost boundary
  change _ = rs (List.finRange I.m) (fun e => I.price e*y e) -
    rs (List.finRange I.m) (fun e => I.nextPrice U b e*y e)
  rw [← rs_sub,← rs_sub]
  apply rs_congr
  intro e _
  unfold nextPrice
  split <;> grind

theorem actual_bill (U : I.Cut) (a : Fin I.n) (F : I.Edges) (b : I.Point)
    (hb : ∀ e, I.cutBit U e = true → 0 ≤ b e) :
    (I.contract U a b hb).cost F =
      I.cost (I.outer U F) + I.boundary U (I.integral F) b := by
  rw [cost_sum,I.cost_sum]
  change rs (List.finRange I.m) (fun e => ind (F e)*I.nextPrice U b e) = _
  unfold boundary
  rw [← rs_add]
  apply rs_congr
  intro e _
  unfold outer diff nextPrice integral
  cases hh : I.inner U e <;> cases hf : F e <;> simp

theorem expand_cost (U : I.Cut) (a : Fin I.n) (F J : I.Edges) (b : I.Point)
    (hb : ∀ e, I.cutBit U e = true → 0 ≤ b e) :
    I.cost (cup (I.outer U F) J) ≤ (I.contract U a b hb).cost F -
      I.boundary U (I.integral F) b + I.cost J := by
  rw [I.actual_bill,Rat.sub_eq_add_neg,Rat.add_assoc (I.cost (I.outer U F)),Rat.add_neg_cancel,Rat.add_zero]
  exact I.cost_union _ _

theorem boundary_nonneg {U : I.Cut} {b y : I.Point}
    (hb : ∀ e, I.cutBit U e = true → 0 ≤ b e)
    (hy : ∀ e, 0 ≤ y e) : 0 ≤ I.boundary U y b := by
  apply rs_nonneg
  intro e _
  apply Rat.mul_nonneg _ (hy e)
  unfold chargeOn
  split
  · exact hb e ‹_›
  · exact Rat.le_refl

theorem boundary_premium (U : I.Cut) (y b₀ : I.Point) (premium : Rat) :
    I.boundary U y (fun e => b₀ e+premium) =
    I.boundary U y b₀ + I.boundaryMass U y*premium := by
  unfold boundaryMass boundary
  rw [← rs_mul,← rs_add]
  apply rs_congr
  intro e _
  unfold chargeOn
  cases I.cutBit U e <;> simp <;> grind

theorem multiple_ports {U : I.Cut} {F : I.Edges} {e d : Fin I.m}
    (he : I.requested U F e) (hd : I.requested U F d) (hne : e ≠ d) :
    2 ≤ I.boundaryMass U (I.integral F) := by
  let f := fun i => I.chargeOn U (fun _ => 1) i * I.integral F i
  have h0 : ∀ i, 0 ≤ f i := by
    intro i
    unfold f chargeOn integral
    split
    · rw [Rat.one_mul]; exact ind_nonneg _
    · rw [Rat.zero_mul]; exact Rat.le_refl
  have h := rs_two hne h0
  have h1 : f e = 1 := by simp [f,chargeOn,integral,he.1,he.2]
  have h2 : f d = 1 := by simp [f,chargeOn,integral,hd.1,hd.2]
  rw [h1,h2] at h
  change 2 ≤ rs (List.finRange I.m) f
  grind

theorem contract_identity (U : I.Cut) (y b₀ : I.Point) {K₀ C₀ Y D E S premium : Rat}
    (hg : K₀ = 2*Y-2*D)
    (load : I.internalCost U y - I.boundary U y b₀ =
      2*Y-I.boundaryMass U y*D+E+S)
    (price : 2*premium = K₀-C₀) :
    2*(I.dropCost U y (fun e => b₀ e+premium)-C₀) =
      2*(2-I.boundaryMass U y)*D+2*(E+S)+(2-I.boundaryMass U y)*(K₀-C₀) := by
  unfold dropCost
  rw [I.boundary_premium]
  have h := congrArg (fun x => I.boundaryMass U y*x) price
  grind

theorem purchase_few {U : I.Cut} {b : I.Point} (F J : I.Edges) (s : Local)
    (hb : ∀ e, I.cutBit U e = true → 0 ≤ b e) (hj : I.cost J ≤ s.C) :
    Purchase s (I.cost J) (I.boundary U (I.integral F) b) :=
  .few hj (I.boundary_nonneg hb (fun _ => ind_nonneg _))

theorem purchase_many {U : I.Cut} {F J : I.Edges} {e d : Fin I.m}
    (b₀ : I.Point) (s : Local) {premium : Rat}
    (he : I.requested U F e) (hd : I.requested U F d) (hne : e ≠ d)
    (hp : 2*premium = s.K₀-s.C)
    (hc : I.cost J ≤ s.K₀+I.boundary U (I.integral F) b₀) :
    Purchase s (I.cost J) (I.boundary U (I.integral F) (fun i => b₀ i+premium)) := by
  refine .many _ _ (I.multiple_ports he hd hne) hc ?_
  rw [I.boundary_premium,← hp]
  grind

end ConstrainedForest.Instance
