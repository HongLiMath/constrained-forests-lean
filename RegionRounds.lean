import ParityCover
/-! Pay at one absolute threshold for the full tables and a smaller threshold for the restricted tables. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 
variable (E₀ : CircuitFinder)

def regLimit (b : Bool) : Rat := if b then (1/16777216)*betaAt j else 1/128
def regionRound (b : Bool) := coverGraph H.P d (H.sampleTree d M L a S)
  E₀ M.root (regLimit j b) (H.regionAux d M L a b)
def regionGraph := H.localBuys d M L a S ++
  (H.regionRound d M L a j S E₀ true ++ H.regionRound d M L a j S E₀ false)
def regionTrial := H.colorGraph d M L a S (H.regionGraph d M L a j S E₀)
  (H.regionTargets d M L a j S)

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

omit t h ha he in
theorem limit_pos (j : Nat) (b : Bool) : 0 < regLimit j b := by
  cases b
  · exact (by decide +kernel : (0:Rat) < 1/128)
  exact Rat.mul_pos (show (0:Rat) < 1/16777216 by decide +kernel) (beta_pos j)

omit t h ha he in
theorem limit_scale (j : Nat) : 16777216*regLimit j true=betaAt j := by
  rw [regLimit,if_pos rfl,←Rat.mul_assoc,show (16777216:Rat)*(1/16777216)=1 by decide +kernel,
    Rat.one_mul]

theorem region_cover (j : Nat) (b : Bool) :
    Covered H.P d (H.sampleTree d M L a S) (regLimit j b) (H.regionAux d M L a b)
      (H.regionRound d M L a j S E₀ b) :=
  covered_graph ha he (limit_pos j b) h.placed.nonneg (t.aux_legal h b) h.ready.root t.tree

theorem region_supported (j : Nat) : Supported (verts H.P) (H.regionGraph d M L a j S E₀) :=
  ((t.prepared.backups_supported h).append t.short_support).append
    ((t.region_cover h ha he j true).support.append (t.region_cover h ha he j false).support)

omit t h ha he in
theorem local_paid : InSet (H.regionGraph d M L a j S E₀) (H.localBuys d M L a S) :=
  fun _ hx => List.mem_append_left _ hx

omit t h ha he in
theorem round_paid (b : Bool) :
    InSet (H.regionGraph d M L a j S E₀) (H.regionRound d M L a j S E₀ b) := by
  intro i hi
  apply List.mem_append_right
  cases b
  · exact List.mem_append_right _ hi
  exact List.mem_append_left _ hi

end Sampled
end ConstrainedForest.Instance.TrailSystem
