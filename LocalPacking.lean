import ConvexRecovery
/-! Tree distributions at a general merger. The criterion refers
only to the degree of the block, not to the degrees of its children. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Strata BSet

def liftRate (a : Rat) := 1/(1-a/2)
theorem lift_value {a : Rat} (ha : 0 ≤ a) (hb : a < 1) :
    0 < 1-a/2 ∧ 0 < liftRate a ∧ liftRate a*(1-a/2)=1 ∧ liftRate a ≤ 1+a := by
  have hh := twice_half a
  have hp : 0 < 1-a/2 := by grind
  have he : liftRate a*(1-a/2) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have hx : 0 < liftRate a := Rat.lt_of_mul_lt_mul_right (by
    rw [Rat.zero_mul,he]; decide +kernel) (Rat.le_of_lt hp)
  refine ⟨hp,hx,he,?_⟩
  apply Rat.le_of_mul_le_mul_right _ hp
  have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hb) (show 0 ≤ a/2 by grind)
  have := congrArg (a*·) hh
  dsimp only at this
  grind

theorem scale_cross {a p q z : Rat} (ha : 0 ≤ a) (hb : a < 1) (hp : 2 ≤ p)
    (he : 2*(p-1) ≤ 2*q+z) (hz : z ≤ a) : p-1 ≤ liftRate a*q + 0 := by
  obtain ⟨h1,h2,h3,_⟩ := lift_value ha hb
  have := twice_half a
  have h4 := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ p-1 by grind) (show 0 ≤ a/2 by grind)
  have h5 : (p-1)*(1-a/2) ≤ q := by grind
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 (Rat.le_of_lt h2)
  rw [Rat.mul_comm (p-1),← Rat.mul_assoc,h3,Rat.one_mul] at h6
  rwa [Rat.add_zero]

namespace Ends
variable {n : Nat} {α : Type} {E : Ends n α} {D : Group n} {xs : List α}
    {w : α → Rat}
theorem between_mul (E : Ends n α) (D : Group n) (xs : List α) (r : α → Rat) (c : Rat) :
    E.between D xs (fun i => c*r i) = c*E.between D xs r := by
  simp only [between,Rat.mul_assoc,rs_smul]
end Ends

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (N : Decomposer (Link I)) (q : Branch I.n) (a : Rat)
def scaledRate (e : Link I) := liftRate a * e.rate H
def pack := (ends M).distribution q.classes (H.localList d M q) (H.scaledRate a) N

variable {H d M N q a} {y : I.Point}
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M) (hl : q.Legal)
    (hs : sub q.top H.P)
include h hm hl hs
theorem scaled_cover (ha : 0 ≤ a) (hb : a < 1)
    (hz : Strata.excess (H.market d M) q.top ≤ a) :
    (ends M).Cover q.top q.classes (H.localList d M q) (H.scaledRate a) 0 := by
  intro D hc hd
  unfold scaledRate
  rw [Ends.between_mul]
  exact scale_cross ha hb (Blocks.two_rank hd) (h.partition_bound hm hl hs hc hd) hz

theorem packing (hn : ConvexRecovery N) (ha : 0 ≤ a) (hb : a < 1)
    (hz : Strata.excess (H.market d M) q.top ≤ a) :
    (ends M).Packed q.top q.classes (H.localList d M q) (H.scaledRate a)
      (H.pack d M N q a) :=
  Ends.decompose hn (H.local_support d M hl) hl.nonempty
    (fun _ he => Rat.mul_nonneg (Rat.le_of_lt (lift_value ha hb).2.1)
      (rate_nn h hm (List.mem_filter.mp he).1)) (h.scaled_cover hm hl hs ha hb hz)

theorem marginals (hn : ConvexRecovery N) (ha : 0 ≤ a) (hb : a < 1)
    (hz : Strata.excess (H.market d M) q.top ≤ a) :
    Capacity (H.localList d M q) (fun e => (1+a)*e.rate H) (H.pack d M N q a) :=
  (h.packing hm hl hs hn ha hb hz).loads.mono fun _ he =>
    Rat.mul_le_mul_of_nonneg_right (lift_value ha hb).2.2.2
      (rate_nn h hm (List.mem_filter.mp he).1)

end Placed
end Instance.TrailSystem
end ConstrainedForest
#print axioms ConstrainedForest.Instance.TrailSystem.Placed.packing
