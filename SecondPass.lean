import SecondPrice
/-! Each participant is charged at its chosen level only. The total cost of all reversions fits b₂^75 W. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def secondPicked := H.secondUndo d M L a N (H.indexAt d M L a q) q
def secondKeep := a q.top && !(H.secondPicked d M L a N q)
def secondFinal := if H.secondKeep d M L a N q then
    H.secondPlan d M a (H.indexAt d M L a q) q else [q]

structure SecondPass (s : I.Site) (W C F : Rat) : Prop where
  round : ∀ j, j < 48 → H.SecondRound d M L a N j s W C F
  cost : ∀ j, j < 48 → F ≤ C+H.secondCost d M L a N j

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

namespace SecondPass
variable (z : H.SecondPass d M L a N s W C F)
include z

theorem start : H.SmallStart d M L a := (z.round 0 (by decide)).start

theorem picked_upper (hq : q ∈ L) :
    (if H.secondPicked d M L a N q then q.weight else 0) ≤
      rs (List.range 48) (fun j => if H.secondUndo d M L a N j q then q.weight else 0) := by
  have hn : ∀ j ∈ List.range 48,
      0 ≤ if H.secondUndo d M L a N j q then q.weight else 0 := by
    intro j _
    split
    · exact Branch_weight_nn z.start.history hq
    · exact Rat.le_refl
  cases ha : a q.top with
  | true => exact rs_ge hn (List.mem_range.mpr (z.start.choose hq ha).1)
  | false =>
    have he : H.secondPicked d M L a N q=false := by
      simp [secondPicked,secondUndo,flagged,ha]
    rw [he,if_neg (by decide)]
    exact rs_nonneg hn

theorem picked_budget :
    rs L (fun q => if H.secondPicked d M L a N q then q.weight else 0) ≤ secondPower 75*W := by
  apply Rat.le_trans (rs_mono (fun _ hq => z.picked_upper hq))
  rw [rs_swap L (List.range 48) (fun q j => if H.secondUndo d M L a N j q then q.weight else 0)]
  apply Rat.le_trans (rs_mono (g:=fun _ => 264*secondPower 80*W)
    (fun j hj => (z.round j (List.mem_range.mp hj)).rejection (z.cost j (List.mem_range.mp hj))))
  rw [rs_const,List.length_range,←Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right
    ((show ∀ x y : Rat, 0 ≤ x → 1000000000*x ≤ y → 48*(264*x) ≤ y by intros;grind)
      _ _ (sp_nn _) (sp_gap (by decide))) (Rat.le_of_lt (z.round 0 (by decide)).input.positive)

#print axioms picked_budget

end SecondPass
end ConstrainedForest.Instance.TrailSystem
