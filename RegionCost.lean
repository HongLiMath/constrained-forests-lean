import RegionalScale
/-! The four simultaneous purchases cost at most the regional budget. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 
variable (E₀ : CircuitFinder)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}
variable {E : Leg I.Vertex} {Z₀ : ConstrainedForest.Links I.n}

open Rect
variable {E₀} (ha : Asinowski) (he : Hierholzer E₀)
include ha he

omit t ha he in
theorem fee_actual (hs : Supported (verts H.P) G) : rs G (H.roadFee d) ≤ rs G (actualFee d) := by
  apply rs_mono
  intro i hm
  unfold roadFee actualFee
  split
  · exact h.placed.nonneg _ _ (mem_verts.mp (hs _ hm).1) (mem_verts.mp (hs _ hm).2)
  exact Rat.le_refl

include hi
theorem region_cost (hf : H.TrailBound d) (hy : rs (H.groups d) (H.outCost d) ≤ uPower 90*W)
    (hj : j ∈ levels) :
    rs (H.regionGraph d M L a j S E₀) (H.roadFee d) ≤ 220000000000*μ*W := by
  apply Rat.le_trans (fee_actual h (t.region_supported h ha he j))
  have hw := Rat.le_of_lt hi.positive
  have hc := regional_low hj hw (t.region_cover h ha he j true).price
    (t.prepared.cheap_vector h hi hf hy)
  have hg := regional_high j (t.region_cover h ha he j false).price
    (t.prepared.full_vector h hi hf hy)
  have hb := t.prepared.backup_total h hi hf
  have hs := t.short_total h hi
  rw [Rat.mul_assoc] at hb hs
  rw [regionGraph,localBuys,rs_append,rs_append,rs_append,Rat.mul_assoc]
  exact (show ∀ a b c e u : Rat, a ≤ 200*u → b ≤ 19000*u → c ≤ 24*u →
    e ≤ 215040000000*u → 0 ≤ u → a+b+(c+e) ≤ 220000000000*u by intros;grind)
    _ _ _ _ _ hb hs hc hg (Rat.mul_nonneg (Rat.le_of_lt mu_spec.1) hw)

end Sampled
end ConstrainedForest.Instance.TrailSystem
