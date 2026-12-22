import RegionVector
/-! Filter the inventory before taking any cut. Both capacity conventions count each physical occurrence once. -/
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

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}
variable {E : Leg I.Vertex} {Z₀ : ConstrainedForest.Links I.n}

omit h in
theorem direct_sum (hr : r ∈ H.sourceBook L a) (b : Bool) (X : I.Cut) :
    loadOn (H.regionDirect d M b r) X =
      rs (H.inventory d M) (fun e => e.rate H * ind (e.localAt r &&
        (!b || H.longTest d e) && e.across X)) := by
  rw [regionDirect,loadOn,ConstrainedForest.boundary,rs_map,rs_filter,localList,rs_filter]
  apply rs_congr
  intro e _
  cases he : e.localAt r with
  | false => simp [Rat.zero_mul,Rat.mul_zero]
  | true =>
    have hh : (X (H.asLeg M e).x != X (H.asLeg M e).y)=e.across X :=
      link_test (M:=M) (t.joined.member _ hr).2.1 he X
    rw [hh]
    change _ * (_ * (_ * e.rate H)) = _
    simp only [ind_true,Bool.true_and,Rat.one_mul,Planar.both]
    exact (show ∀ x y z : Rat, x*(y*z)=z*(x*y) by intros;grind) _ _ _

omit h in
theorem full_direct (hr : r ∈ H.sourceBook L a) (X : I.Cut) :
    loadOn (H.regionDirect d M false r) X=H.sourceCut d M r X := by
  rw [t.direct_sum hr,sourceCut,←spend_eval,spend]
  simp only [Bool.not_false,Bool.true_or,Bool.and_true]
  rfl

omit t h in
theorem vector_load (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (r : Branch I.n) (b : Bool) (X : I.Cut) :
    loadOn (H.regionVector d M L a b r) X=loadOn (H.regionDirect d M b r) X+
      rs (H.atSource d L a r) (fun j => loadOn (H.regionTable d M b j) X) := by
  rw [regionVector,load_add]
  exact congrArg (_+·) (rs_flat _ _ _)

theorem direct_le_vector (X : I.Cut) (b : Bool) (r : Branch I.n) :
    loadOn (H.regionDirect d M b r) X ≤ loadOn (H.regionVector d M L a b r) X := by
  rw [vector_load]
  exact (show ∀ a b : Rat, 0 ≤ b → a ≤ a+b by intros;grind) _ _
    (rs_nonneg fun _ hj => (t.core_legal h hj b).load _)

end Sampled
end ConstrainedForest.Instance.TrailSystem
