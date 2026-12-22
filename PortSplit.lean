import TraceMeter
/-! Partition the mass of a binary source according to its landing side. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def port (X : I.Cut) (b : Bool) := H.sourceCut d M o.parent (wing o.child X b)
def minPort (X : I.Cut) := least (H.port d M o X false) (H.port d M o X true)
def outWing (X : I.Cut) := wing o.child X (!(X (repEdge M S o.parent).1))
def progressAt := meter j (H.augTrace d M L a S q o.child) (H.augTrace d M L a S q o.parent.top)
def attemptAt :=
  let v := H.minPort d M o (H.splitLabel d M L a S q)
  if sourceFlag L a o.parent.top && decide (H.augTrace d M L a S q o.child < betaAt j)
    && decide (v < etaAt j) then v else 0

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

theorem port_indicator (he : up A p ≠ up A l) (X : I.Cut) (b : Bool) :
    ind (up (wing A X b) p != up (wing A X b) l) +
    ind (up (wing A X (!b)) p != up (wing A X (!b)) l)=1 := by
  have heq (c : Bool) (p : Node I.n) :
      up (wing A X c) p = (up A p && (up X p == c)) := by
    apply Bool.eq_iff_iff.mpr
    simp [up_wing]
  rw [heq,heq,heq,heq]
  cases hp : up A p <;> cases hl : up A l <;>
    cases up X p <;> cases up X l <;> cases b <;> first | decide +kernel | grind

theorem port_partition (hl : r.Legal) (hk : r.kids.length=2) (ha : A ∈ r.kids)
    (X : I.Cut) (b : Bool) :
    H.sourceCut d M r (wing A X b)+H.sourceCut d M r (wing A X (!b))=H.nodeMass d M r := by
  rw [sourceCut,sourceCut,←eval_add,nodeMass,Strata.load]
  congr 1
  funext i j
  cases ho : r.owns i j with
  | false => simp
  | true => exact port_indicator (binary_port hl hk ha ho) X b

theorem smaller_port (b : Bool) : H.minPort d M o X ≤ H.port d M o X b := by
  cases b
  · exact least_left _ _
  · exact least_right _ _

theorem Arena.min_nn (h : H.Arena d M s) (o : Rise I.n) (X : I.Cut) :
    0 ≤ H.minPort d M o X :=
  least_bound (h.source_nonneg _ _) (h.source_nonneg _ _)
end ConstrainedForest.Instance.TrailSystem
