import PathCharges
/-! Combine the path charges at one threshold and sum over all 64 indices. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def levelBill (m : BlendLaw I) := rs (H.ordList L a) fun q =>
  H.pathBill d M L a j q S m*q.p
def levelLoss := rs (H.ordList L a) fun q => H.pathLoss d M L a j q S*q.p
def fees (m : BlendLaw I) := rs levels fun j => H.levelBill d M L a j S m
def losses := rs levels fun j => H.levelLoss d M L a j S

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
include t h

omit t h in
theorem level_const (x : Rat) : rs levels (fun _ => x) = 64*x := by
  rw [rs_const,levels,List.length_range,Rat.natCast_ofNat]

omit t h in
theorem restoration (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (S : Choice I) :
    rs (H.ordList L a) (fun q => H.restoreFee d M L a q S*q.p) =
    (1/unitCF)*rs (H.freeList d M L a S) Branch.p := by
  rw [freeList,rs_filter,←rs_smul]
  exact rs_congr fun _ _ => Rat.mul_assoc _ _ _

include hi hn in
theorem level_mean (hj : j ∈ levels) :
    H.levelBill d M L a j S (H.sourceLaw d M L a N) ≤ (1/1250)*H.Wzero L a := by
  rw [←ordinary_sum,←rs_smul]
  exact rs_mono fun _ hq =>
    Rat.mul_le_mul_of_nonneg_right (t.path_mean h hi hn hj hq) (Rat.le_of_lt (t.ord_pos hq))

theorem level_paid (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) (j : Nat) :
    H.levelLoss d M L a j S ≤ H.levelBill d M L a j S m +
      (1/unitCF)*rs (H.freeList d M L a S) Branch.p := by
  rw [←restoration,levelBill,←rs_add]
  apply rs_mono
  intro q hq
  rw [←Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_right (t.path_paid h hq he j) (Rat.le_of_lt (t.ord_pos hq))

theorem losses_nn : 0 ≤ H.losses d M L a S :=
  rs_nonneg fun _ _ => rs_nonneg fun _ hq =>
    Rat.mul_nonneg (t.path_nn h _ _) (Rat.le_of_lt (t.ord_pos hq))

include hi hn in
theorem fees_mean :
    H.fees d M L a S (H.sourceLaw d M L a N) ≤ 64*((1/1250)*H.Wzero L a) := by
  rw [←level_const]
  exact rs_mono fun _ hj => t.level_mean h hi hn hj

theorem losses_paid (he : ∀ r ∈ H.sourceBook L a, m r=pure (S r)) :
    H.losses d M L a S ≤ H.fees d M L a S m +
      64*((1/unitCF)*rs (H.freeList d M L a S) Branch.p) := by
  rw [←level_const,fees,←rs_add]
  exact rs_mono fun _ _ => t.level_paid h he _

end Sampled
end ConstrainedForest.Instance.TrailSystem
