import FixedPrices
/-! The deterministic tree satisfies all three estimates. Its loss bound already accounts for the signed credits. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

structure FixedTree (W C F : Rat) (S : Choice I) : Prop where
  sampled : H.Sampled d M L a W S
  gap_le : H.baseGap d L a S C F ≤ uPower 35*W
  loss_le : H.losses d M L a S ≤ 64*((1/1000)*H.Wzero L a)
  extra_le : H.treeExtra d L a S+C ≤ 100*μ*W

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Prepared
variable (g : H.Prepared d M L a W) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (hn : ConvexRecovery N)
include g h hi hn

theorem fixed_tree (hf : H.TrailBound d)
    (hc : H.Compared d C F (H.twinZeros d M L a (H.chooseTree d M L a N))) :
    H.FixedTree d M L a W C F (H.chooseTree d M L a N) := by
  obtain ⟨t,he,hs⟩ := g.selection h hi hn
  obtain ⟨hb,hl⟩ := t.loss_estimate h hi hn hf hc he hs
  exact ⟨t,hb,hl,t.extra_small h hi hb⟩
#print axioms fixed_tree

end Prepared
end ConstrainedForest.Instance.TrailSystem
