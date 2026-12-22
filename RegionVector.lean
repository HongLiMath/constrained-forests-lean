import QuietPairs
/-! Two labelled capacity vectors per source. The restricted vector uses only expensive links and the restricted tables. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def longTest (e : Link I) := decide (10*e.price H d < e.ticket H d)
def asLeg (e : Link I) : Leg I.Vertex := ⟨(ends M).left e,(ends M).right e,e.rate H⟩
def regionDirect (b : Bool) (r : Branch I.n) :=
  ((H.localList d M r).filter fun e => !b || H.longTest d e).map (H.asLeg M)
def regionTable (b : Bool) (j : Key I) :=
  if b then H.cheapLinks d M j else H.fullLinks d M j
def regionVector (b : Bool) (r : Branch I.n) := H.regionDirect d M b r ++
  (H.atSource d L a r).flatMap (H.regionTable d M b)
def regionList := (H.sourceBook L a).filter fun r => !sourceFlag L a r.top
def regionAux (b : Bool) := (H.regionList L a).flatMap (H.regionVector d M L a b)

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

omit t h in
theorem proper_region : r ∈ H.regionList L a ↔ r ∈ H.sourceBook L a ∧ sourceFlag L a r.top=false := by
  simp [regionList]

theorem direct_legal (hr : r ∈ H.sourceBook L a) (b : Bool) :
    legal r.top (H.regionDirect d M b r) := by
  intro E he
  obtain ⟨e,he',rfl⟩ := List.mem_map.mp he
  have hu := (List.mem_filter.mp he').1
  obtain ⟨_,_,hx,hy,_⟩ := end_info M (t.joined.member _ hr).2.1 (e:=e)
    (List.mem_filter.mp hu).2
  exact ⟨hx,hy,rate_nn h.placed h.ready (List.mem_filter.mp hu).1⟩

theorem core_legal (hj : j' ∈ H.atSource d L a r) (b : Bool) :
    legal r.top (H.regionTable d M b j') := by
  have hs := t.prepared.table_sites h hj
  have hg := (atSource_iff.mp hj).1
  cases b
  · exact (h.placed.full_table h.ready hg).valid.widen hs
  exact (h.placed.cheap_table h.ready hg).valid.widen hs

theorem vector_legal (hr : r ∈ H.sourceBook L a) (b : Bool) :
    legal r.top (H.regionVector d M L a b r) := by
  apply (t.direct_legal h hr b).add
  intro E he
  obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp he
  exact t.core_legal h hj b _ he

theorem aux_legal (b : Bool) : legal H.P (H.regionAux d M L a b) := by
  intro E he
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp he
  have hr' := (proper_region.mp hr).1
  exact ((t.vector_legal h hr' b).widen (t.joined.member _ hr').1) E he

end Sampled
end ConstrainedForest.Instance.TrailSystem
