import BinaryPorts
/-! Separating the exterior capacity of the parent from all other incoming mass. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Arena
variable (h : H.Arena d M s)
include h

theorem other_two (hd : disj U V) :
    H.otherMass d M r A U + H.otherMass d M r A V ≤ H.otherMass d M r A A := by
  rw [otherMass,otherMass,otherMass,←eval_add]
  unfold evaluate
  apply rs_mono
  intro i hi
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.placed.market_ok h.ready).nn _ hi)
  dsimp only
  cases r.owns i.x i.y with
  | true => simp;exact Rat.le_refl
  | false =>
    simp only [Bool.not_false,Bool.true_and]
    have hx := up_disj hd i.x
    have hy := up_disj hd i.y
    cases ha : lands A U i.x i.y <;> cases hb : lands A V i.x i.y <;>
      cases hc : lands A A i.x i.y <;> first | decide +kernel | skip
    all_goals
      have := lands_iff (A:=A) (U:=A) (p:=i.x) (l:=i.y)
      have := lands_iff (A:=A) (U:=U) (p:=i.x) (l:=i.y)
      have := lands_iff (A:=A) (U:=V) (p:=i.x) (l:=i.y)
      grind

theorem source_cup (r : Branch I.n) (U V : I.Cut) :
    H.sourceCut d M r (cup U V) ≤ H.sourceCut d M r U+H.sourceCut d M r V := by
  rw [sourceCut,sourceCut,sourceCut,←eval_add]
  unfold evaluate
  apply rs_mono
  intro i hi
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.placed.market_ok h.ready).nn _ hi)
  dsimp only
  rw [up_cup,up_cup]
  cases r.owns i.x i.y <;> cases up U i.x <;> cases up U i.y <;>
    cases up V i.x <;> cases up V i.y <;> decide +kernel

theorem source_nonneg (r : Branch I.n) (X : I.Cut) : 0 ≤ H.sourceCut d M r X :=
  eval_nonneg (h.placed.market_ok h.ready).nn (fun _ _ => ind_nonneg _)

end Arena
end ConstrainedForest.Instance.TrailSystem
