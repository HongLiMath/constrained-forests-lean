import PortSplit
/-! The clipped increments telescope exactly, regardless of how the trace stops. -/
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

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

theorem clip_total (hq : q ∈ H.ordList L a) (hβ : 0 < β) :
    rs (ascent (H.sourceBook L a) q) (fun o =>
      least (H.augTrace d M L a S q o.parent.top) β -
      least (H.augTrace d M L a S q o.child) β)=least (H.augTrace d M L a S q H.P) β := by
  have hr := (ordinary_iff.mp hq).1
  apply t.joined.ascent_total hr (t.joined.member _ hr).2.2.1
    (fun A => least (H.augTrace d M L a S q A) β)
  rw [t.aug_origin h hq,least,if_pos (Rat.le_of_lt hβ)]

theorem progress_total (hq : q ∈ H.ordList L a) (j : Nat) :
    rs (ascent (H.sourceBook L a) q) (H.progressAt d M L a j q S) =
    (1/betaAt j)*least (H.augTrace d M L a S q H.P) (betaAt j) := by
  unfold progressAt meter
  rw [rs_smul,t.clip_total h hq (beta_pos j)]

theorem progress_max (hq : q ∈ H.ordList L a) (j : Nat) :
    rs (ascent (H.sourceBook L a) q) (H.progressAt d M L a j q S) ≤ 1 := by
  rw [t.progress_total h hq]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (least_right _ _)
    (Rat.le_of_lt (inv_pos (beta_pos j)))) (by rw [inv_right (beta_pos j)]; exact Rat.le_refl)

theorem progress_full (hq : q ∈ H.ordList L a) (he : betaAt j ≤ H.augTrace d M L a S q H.P) :
    rs (ascent (H.sourceBook L a) q) (H.progressAt d M L a j q S) = 1 := by
  rw [t.progress_total h hq,Rat.le_antisymm (least_right _ _) (least_bound he Rat.le_refl),
    inv_right (beta_pos j)]

theorem asc_mono (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.augTrace d M L a S q o.child ≤ H.augTrace d M L a S q o.parent.top :=
  t.aug_mono h (t.joined.step_sub (List.mem_filter.mp ho).1)

theorem progress_nn (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    0 ≤ H.progressAt d M L a j q S o := meter_nn j (t.asc_mono h ho)

theorem progress_one (hq : q ∈ H.ordList L a) (j : Nat) (ho : o ∈ ascent (H.sourceBook L a) q) :
    H.progressAt d M L a j q S o ≤ 1 :=
  meter_max j (t.aug_nn h hq (ascent_iff.mp ho).2.2) _
#print axioms progress_full

end Sampled
end ConstrainedForest.Instance.TrailSystem
