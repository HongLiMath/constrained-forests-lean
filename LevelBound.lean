import SplitGrowth
/-! The number of local mergers grows monotonically and never reaches the original arity. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

variable {z b : Rat} {K : Nat}

variable {a : Nat → Rat} {j : Nat} {r : Branch n}

structure Ladder (h : Mask n → Rat) (a : Nat → Rat) (K : Nat) (q : Branch n) : Prop where
  legal : q.Legal
  first : Capped q.p K (bounded h (a 0)) q
  mono : ∀ j, a j ≤ a (j+1)

namespace Ladder
variable (u : Ladder h a K q)
include u
theorem stage (j : Nat) : Stage h a K q j := by
  induction j with
  | zero => exact Layout.sole u.legal u.first (fun _ ha => ha)
  | succ j ih => exact (ih.advance u.legal (u.mono j)).1

theorem refineAt (j : Nat) : Refinement q (levels h a q j) :=
  Layout.change (u.stage j) (fun _ _ hr => hr.price)

theorem count (j : Nat) : (levels h a q j).length < K := by
  have hb := (u.refineAt j).count u.legal
  unfold Branch.k at hb
  have hx : ((levels h a q j).length:Rat) < (q.kids.length:Rat) :=
    (show ∀ x y : Rat, x ≤ y-1 → x < y by intros;grind) _ _ hb
  exact Nat.lt_of_lt_of_le (Rat.natCast_lt_natCast.mp hx) u.first.bound

theorem growth (j : Nat) : (levels h a q j).length ≤ (levels h a q (j+1)).length :=
  ((u.stage j).advance u.legal (u.mono j)).2.1

theorem stable_gap (hk : K ≤ 24) (hs : levelStable h a q j=true) (hr : r ∈ levels h a q j)
    (hc : ∀ S, Subfamily r.kids S → cut h w S=h (unite S)) :
    Gap r.kids h w (a (j+1)) :=
  weak_absent (((u.refineAt j).member _ hr).2.1.unique)
    (Nat.le_trans (Layout.member (u.stage j) _ hr).2.2.bound hk)
    (((u.stage j).advance u.legal (u.mono j)).2.2 hs _ hr) hc
end Ladder
end ConstrainedForest.Cuts
