import EscapeIndex
/-! Combining all record and exception bounds reduces the escape estimate to the two types of exchanges. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

structure BaseComparisons (C F : Rat) (E₀ : CircuitFinder) : Prop where
  free : H.Compared d C F (H.twinZeros d M L a S)
  binary : H.Compared d C F (H.binaryTrial d M L a S)
  regional : ∀ j ∈ levels, H.Compared d C F (H.regionTrial d M L a j S E₀)
  diffuse : ∀ j ∈ levels, H.Compared d C F (H.diffuseTrial d M L a N j)
  exceptional : ∀ j ∈ levels, H.Compared d C F (H.exceptionTrial d M L a j S)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace FixedTree
variable (t : H.FixedTree d M L a W C F S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N) {E₀ : CircuitFinder}
    (ha : Rect.Asinowski) (he : Hierholzer E₀)
include t h hi ht hn ha he

theorem escape_reduction (hw : H.massCost=W) (hb : H.Dstar d ≤ gammaCF^90*H.massCost)
    (hf : H.TrailBound d) (hc : H.BaseComparisons d M L a N S C F E₀)
    (htop : ∀ j ∈ levels, rs (H.nearPosts d M L a j S) (H.stopPrice d M L a j S) ≤ uPower 20*W)
    (hdbl : ∀ j ∈ levels, rs (H.farPosts d M L a j S) (H.stopPrice d M L a j S) ≤
       (51/100)*H.escapeCost d M L a j S+uPower 20*W) :
    ∃ j ∈ levels, H.escapeCost d M L a j S < (44/100)*W := by
  have u := t.sampled
  have hy : rs (H.groups d) (H.outCost d) ≤ uPower 90*W := by
    have hs := h.placed.out_total hb
    rw [hw] at hs
    exact Rat.le_trans hs (Rat.mul_le_mul_of_nonneg_right
      (hp_anti (show 2200*90 ≤ 70*L₂ by decide +kernel)) (Rat.le_of_lt hi.positive))
  refine escape_index (X:=fun j => H.escapeCost d M L a j S)
    (R:=fun j => H.regionPrice d M L a j S)
    (Y:=fun j => rs (H.cleanExceptions d M L a j S) (H.stopPrice d M L a j S))
    (D:=fun j => H.levelLoss d M L a j S)
    hi.positive (u.prepared.two_prices h hi).2.1
    (u.binary_cost h hi ht h.placed.nonneg hf hc.binary t.gap_le) t.loss_le t.gap_le ?_
    (fun j hj => u.region_bound h hi ha he ht hf hy hj t.gap_le (hc.regional j hj))
    (fun j hj => u.exception_estimate h hi ht hn hj hw hb hf t.gap_le
      (hc.diffuse j hj) (hc.exceptional j hj))
  intro j hj
  have hs := u.escape_balance h hf hc.free j
  rw [posts_split] at hs
  have hg := price_add (htop j hj) (hdbl j hj)
  exact Rat.le_trans hs (Rat.add_le_add_right.mpr (Rat.add_le_add_left.mpr
    (Rat.le_trans hg ((show ∀ x y : Rat, x+(y+x)≤y+2*x by intros;grind) _ _))))
#print axioms escape_reduction

end FixedTree
end ConstrainedForest.Instance.TrailSystem
