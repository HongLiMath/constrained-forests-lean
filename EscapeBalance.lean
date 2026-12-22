import SuccessCharges
/-! Price outside the root path is accounted for by the two record types, losses, successful stops, and free edges. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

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
include t

theorem root_price (j : Nat) :
    rs (H.ordList L a) (fun q => ind (H.atRoot d M L a j q S)*q.p) ≤
    H.topPrice d M L a j S + rs (H.freeList d M L a S) Branch.p := by
  rw [topPrice,visible,freeList,rs_filter,rs_filter,←rs_add]
  apply rs_mono
  intro q hq
  rw [←Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_right (t.root_flag hq j) (Rat.le_of_lt (t.ord_pos hq))

include h
theorem classify_price (j : Nat) :
    H.Wzero L a ≤ H.binaryPrice d M L a j S + H.regionPrice d M L a j S +
      H.levelLoss d M L a j S + H.successPrice d M L a j S +
      rs (H.ordList L a) (fun q => ind (H.atRoot d M L a j q S)*q.p) := by
  rw [←ordinary_sum,binaryPrice,regionPrice,levelLoss,successPrice,
    ←rs_add,←rs_add,←rs_add,←rs_add]
  apply rs_mono
  intro q hq
  rw [←Rat.add_mul,←Rat.add_mul,←Rat.add_mul,←Rat.add_mul]
  have hh := Rat.mul_le_mul_of_nonneg_right (t.path_balance h hq j) (Rat.le_of_lt (t.ord_pos hq))
  rw [Rat.one_mul] at hh
  exact hh

theorem escape_balance (hf : H.TrailBound d) (hc : H.Compared d C F (H.twinZeros d M L a S))
    (j : Nat) :
    H.escapeCost d M L a j S ≤ H.binaryPrice d M L a j S + H.regionPrice d M L a j S +
      H.levelLoss d M L a j S + rs (H.cleanExceptions d M L a j S) (H.stopPrice d M L a j S) +
      rs (H.keptPosts d M L a j S) (H.stopPrice d M L a j S) + H.baseGap d L a S C F := by
  have hh := t.classify_price h j
  rw [paid_split] at hh
  exact (show ∀ a b c e r t g x : Rat, a ≤ b+(c+e)+r → r≤t+g → g≤x →
    a-t≤b+c+e+x by intros;grind) _ _ _ _ _ _ _ _ hh (t.root_price j)
      (t.free_total h.placed.nonneg hf hc)

end Sampled
end ConstrainedForest.Instance.TrailSystem
