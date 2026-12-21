import Site
/-! Linear identities for internal weights, ports and edge capacities. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
variable {n : Nat}

theorem pair_rs {α : Type} (x : Fin n → Rat) (vs : List α) (f : α → Fin n → Rat) :
    pairCost x (fun i => rs vs (fun v => f v i)) = rs vs (fun v => pairCost x (f v)) := by
  unfold pairCost
  rw [rs_swap vs]
  exact rs_congr (fun _ _ => (rs_smul _ _ _).symm)

theorem pair_scale (x : Fin n → Rat) (c : Rat) (f : Fin n → Rat) :
    pairCost x (fun i => c*f i) = c*pairCost x f := by
  unfold pairCost
  rw [← rs_smul]
  apply rs_congr
  intro i _
  grind

theorem pair_sub (x a b : Fin n → Rat) :
    pairCost x (fun e => a e-b e) = pairCost x a-pairCost x b := by
  unfold pairCost
  rw [← rs_sub]
  apply rs_congr
  intro e _
  grind

namespace Instance
variable (I : Instance)
def within (U : I.Cut) (y : I.Point) : I.Point := fun e => if I.inner U e then y e else 0
def across (U : I.Cut) (y : I.Point) : I.Point := fun e => if I.cutBit U e then y e else 0

theorem within_eq (U : I.Cut) (y c : I.Point) : I.insideSum U y c = pairCost (I.within U y) c := by
  apply rs_congr
  intro e _
  unfold within
  split <;> simp

theorem across_eq (U : I.Cut) (y c : I.Point) : I.boundary U y c = pairCost (I.across U y) c := by
  apply rs_congr
  intro e _
  unfold chargeOn across
  split <;> simp [Rat.mul_comm]

theorem within_nonneg {y : I.Point} (hy : ∀ e, 0 ≤ y e) (U : I.Cut) (e : Fin I.m) :
    0 ≤ I.within U y e := by
  unfold within
  split
  · exact hy e
  · exact Rat.le_refl
theorem within_pos (U : I.Cut) (y : I.Point) (e : Fin I.m) :
    0 < I.within U y e ↔ I.internalEdges U y e = true := by
  cases hh : I.inner U e <;> simp [within,internalEdges,cap,support,hh]

theorem p_within (U X : I.Cut) (y : I.Point) : I.pCut U y X = I.capY (I.within U y) X := by
  rw [I.capY_sum]
  apply rs_congr
  intro e _
  unfold within
  split <;> simp

theorem p_rate (U : I.Cut) (hz : I.f U = false) (y : I.Point) (B : I.Partition) :
    I.insideSum U y ((I.restricted U hz).rate B) =
      rs (List.finRange I.n) (fun v => ind ((I.restricted U hz).act B v)*I.pCut U y (B.fiber v)) := by
  rw [I.within_eq,(I.restricted U hz).rate_charge]
  apply rs_congr
  intro v _
  rw [I.p_within]
  rfl

theorem a_rate (U : I.Cut) (hz : I.f U = false) (y : I.Point) (B : I.Partition) :
    I.outsideSum U y (fun u => ind ((I.restricted U hz).activeAt B u)) =
      rs (List.finRange I.n) (fun v => ind ((I.restricted U hz).act B v)*I.aCut U y (B.fiber v)) := by
  let G := I.restricted U hz
  unfold outsideSum aCut
  simp only [I.across_eq,← pair_scale]
  rw [← pair_rs]
  apply congrArg (pairCost (I.across U y))
  funext e
  let u := I.port U e
  change ind (G.activeAt B u) = rs (List.finRange I.n) (fun v => ind (G.act B v)*ind (B.fiber v u))
  rw [rs_one (a:=B.rep u)]
  · rw [G.act_rep,show B.fiber (B.rep u) u = true from B.fiber_mem.mpr rfl,ind_true,Rat.mul_one]
  · intro v hv
    have h0 : B.fiber v u = false := Bool.eq_false_iff.mpr (fun h => hv (B.fiber_mem.mp h).symm)
    rw [h0,ind_false,Rat.mul_zero]

theorem rate_identity (U : I.Cut) (hz : I.f U = false) (y : I.Point) (B : I.Partition) :
    let G := I.restricted U hz
    I.insideSum U y (G.rate B) + I.outsideSum U y (fun u => ind (G.activeAt B u)) =
      rs (List.finRange I.n) (fun v => ind (G.act B v)*I.capY y (cap U (B.fiber v))) := by
  dsimp only
  rw [I.p_rate,I.a_rate,← rs_add]
  apply rs_congr
  intro v _
  rw [I.cut_partition,Rat.mul_add]

theorem idle_identity (U : I.Cut) (hz : I.f U = false) (y : I.Point) (B : I.Partition) :
    let G := I.restricted U hz
    I.outsideSum U y (fun u => ind (G.activeAt B u)) +
    I.outsideSum U y (fun u => ind (!(G.activeAt B u))) = I.boundaryMass U y := by
  dsimp only
  unfold outsideSum boundaryMass
  rw [I.across_eq,I.across_eq,I.across_eq,← pair_add]
  apply congrArg (pairCost (I.across U y))
  funext e
  exact (show ∀ b : Bool, ind b + ind (!b) = 1 by intro b; cases b <;> simp) _

end Instance
end ConstrainedForest
