import DiffusePlan
/-! Bound the interference probabilities without ever treating the constituent links of a regional drawing as independent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi hn

theorem diffuse_cap (hj : j ∈ levels) (ho : o ∈ H.diffuseList d M L a j)
    (hr : r ∈ H.sourceBook L a) :
    (H.sourceLaw d M L a N r).event (interferes o r) ≤ 1-unitCF := by
  apply Rat.le_trans (t.other_hit h hi hn hr o)
  split
  · have hu := up_small (by decide : 0 < 1)
    rw [up_one] at hu
    exact (show ∀ x : Rat, x < 1 → 0 ≤ 1-x by intros;grind) _ hu
  next he =>
    have h1 := spread_iff.mp (diffuse_iff.mp ho).2.2.2.2 _ hr he
    have h2 := Rat.mul_le_mul_of_nonneg_left
      ((show ∀ x y : Rat, x < 1-y → 0 < y → x ≤ 1 by intros;grind) _ _ h1 (tau_pos j))
      (Rat.le_of_lt slack_bounds.2.1)
    rw [Rat.mul_one] at h2
    exact (show ∀ x y z a b u : Rat, x < 1-4*b → y*x ≤ y → y ≤ a →
      1000000000*a ≤ b → u ≤ b → 0 < b → z=u → (1+y)*x ≤ 1-z by intros;grind)
      _ _ _ _ _ _ h1 h2 slack_bounds.2.2.2.1 (sub_unit hj) (level_unit hj) (beta_pos j) rfl

theorem diffuse_sum (ho : o ∈ H.diffuseList d M L a j) :
    10*rs (H.sourceBook L a) (fun r => (H.sourceLaw d M L a N r).event (interferes o r)) ≤ 11 := by
  let f := fun r : Branch I.n => H.sourceCut d M r o.child
  let s' := 1+sourceSlack
  let w := fun r : Branch I.n => (H.sourceLaw d M L a N r).event (interferes o r)
  let p := fun r : Branch I.n => if r=o.parent then s'*f r else 0
  have hp := diffuse_parent ho
  have hl := (ordinary_iff.mp hp).1
  have hh : rs (H.sourceBook L a) (fun r => w r+p r) ≤ rs (H.sourceBook L a) (fun r => s'*f r) := by
    apply rs_mono
    intro r hr
    have hc := t.other_hit h hi hn hr o
    change w r ≤ if r=o.parent then 0 else s'*f r at hc
    unfold p
    split
    next he => rw [if_pos he] at hc;exact (show ∀ x y : Rat, x ≤ 0 → x+y ≤ y by intros;grind) _ _ hc
    next he => rw [if_neg he] at hc;rw [Rat.add_zero];exact hc
  rw [rs_add,rs_single t.joined.unique (f:=p) hl (by intro r _ he;simp [p,he]),rs_smul] at hh
  have hz := Rat.add_nonneg (by decide +kernel : (0:Rat) ≤ 1) (Rat.le_of_lt slack_bounds.2.1)
  have hg := Rat.le_trans hh (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (t.total_sources h o.child) (diffuse_iff.mp ho).2.2.2.1) hz)
  have ha : p o.parent = s'*H.nodeMass d M o.parent := by
    rw [show p o.parent=s'*f o.parent by simp [p]]
    exact congrArg (s' * ·) (port_all (t.ord_legal hp) (t.ord_len hp)
      (rises_iff.mp (diffuse_iff.mp ho).1).2)
  rw [ha] at hg
  have h1 := Rat.mul_le_mul_of_nonneg_left (t.rep_mass h hp).1 hz
  have h2 := Rat.mul_le_mul_of_nonneg_left (up_small (by decide : 0 < 90) |> Rat.le_of_lt)
    (Rat.le_of_lt slack_bounds.2.1)
  exact (show ∀ x m u z : Rat, x+(1+z)*m ≤ (1+z)*(2+u) → (1+z)*(1-u) ≤ (1+z)*m →
    z*u ≤ z*1 → z ≤ u → 1000000000*u ≤ 1 → 10*x ≤ 11 by intros;grind)
    _ _ _ _ hg h1 h2 slack_bounds.2.2.2.1 (up_tiny (by decide))

end Sampled
end ConstrainedForest.Instance.TrailSystem
