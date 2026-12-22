import RecordBounds
/-! A price decomposition for each edge and each threshold, with a separate root term. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def atRoot := decide (H.augTrace d M L a S q H.P < betaAt j)
def joint := rs levels fun j => H.binaryWeight d M L a j q S o
def oppositeMass := H.sourceCut d M o.parent (outWing M S o (H.splitLabel d M L a S q))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

theorem classification (hq : q ∈ H.ordList L a) (j : Nat) :
    let R := ascent (H.sourceBook L a) q
    1 ≤ rs R (H.binaryWeight d M L a j q S) + rs R (H.regionWeight d M L a j q S) +
      rs R (H.invalidWeight d M L a j q S) + rs R (fun o => ind (H.redirect d M L a j q S o)) +
      rs R (fun o => ind (H.veer d M L a j q S o)) + ind (H.atRoot d M L a j q S) := by
  dsimp only
  have hh : 1 ≤ rs (ascent (H.sourceBook L a) q) (H.progressAt d M L a j q S) +
      ind (H.atRoot d M L a j q S) := by
    unfold atRoot
    by_cases he : H.augTrace d M L a S q H.P < betaAt j
    · rw [decide_eq_true he,ind_true]
      exact (show ∀ a : Rat, 0 ≤ a → 1 ≤ a+1 by intros;grind)
        _ (rs_nonneg (fun _ ho => t.progress_nn h _ ho))
    rw [t.progress_full h hq (Rat.not_lt.mp he),decide_eq_false he,ind_false,Rat.add_zero]
    exact Rat.le_refl
  refine Rat.le_trans hh (price_add ?_ Rat.le_refl)
  rw [←rs_add,←rs_add,←rs_add,←rs_add]
  apply rs_mono
  intro o ho
  rw [←split_record]
  exact t.meter_partition h hq j ho

theorem joint_nn (ho : o ∈ ascent (H.sourceBook L a) q) : 0 ≤ H.joint d M L a q S o :=
  rs_nonneg fun _ _ => t.binary_nn h _ ho

theorem joint_total (hq : q ∈ H.ordList L a) :
    rs (ascent (H.sourceBook L a) q) (H.joint d M L a q S) ≤ 64 := by
  unfold joint
  rw [rs_swap]
  exact Rat.le_trans (rs_mono fun j _ => t.binary_total h hq j)
    (by rw [rs_const];decide +kernel)
#print axioms classification

end Sampled
end ConstrainedForest.Instance.TrailSystem
