import ReachMass
/-! Bounds per child after multiplying by the common marginal allowance. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

theorem entry_arithmetic {a c x y b : Rat} (ha : 0 ≤ a) (hh : a ≤ 1)
    (hc : 2*c+b=x+y) (hx : x ≤ 2+a) (hy : y ≤ 2+a) (hb : 2 ≤ b) :
    (1+2*a)*c ≤ 1+6*a ∧ (1000000000*a ≤ b-2 → (1+2*a)*c ≤ 1-100*a) := by
  have he : c ≤ 2 := by grind
  have ht := Rat.mul_le_mul_of_nonneg_left he ha
  grind

namespace StableNode
variable (u' : H.StableNode d M j q) (h : H.Placed d y) (hm : H.Ready M)
include u' h hm

theorem rough (ha : A ∈ q.kids) :
    (1+secondRate j)*H.reachMass d M q A ≤ 1+6*heightAt j := by
  have hc := reach_identity (H:=H) (d:=d) (M:=M) u'.legal ha
  have hh := h.reach_bound hm u'.legal u'.included ha
  exact (entry_arithmetic (height_nn j) (Rat.le_of_lt (height_bounds j).1)
    hc u'.parent (u'.children _ ha)
    ((show ∀ x b y z : Rat, 2*x+b=y+z → 2*x+2 ≤ y+z → 2 ≤ b by intros;grind) _ _ _ _ hc hh)).1

theorem sharp (hj : j < 48) (hk : 3 ≤ q.kids.length) (ha : A ∈ q.kids) :
    (1+secondRate j)*H.reachMass d M q A ≤ 1-100*heightAt j := by
  have hd := u'.legal.unique
  have hu := without_sub hd A
  have hm' := remaining_size hd ha
  have hg := u'.gap _ hu (by omega) (without_shorter hd ha)
  rw [h.pair_cut hm u'.legal.toDivision hu] at hg
  have hb := Rat.le_trans (price_add (Rat.le_refl (a:=2)) (height_gap hj)) hg
  have hh := (show ∀ a b : Rat, 0 ≤ a → 2+1000000000*a ≤ b →
    2 ≤ b ∧ 1000000000*a ≤ b-2 by intros;grind) _ _ (height_nn j) hb
  exact (entry_arithmetic (height_nn j) (Rat.le_of_lt (height_bounds j).1)
    (reach_identity u'.legal ha) u'.parent (u'.children _ ha) hh.1).2 hh.2
end StableNode
end ConstrainedForest.Instance.TrailSystem
