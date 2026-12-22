import RootEdges
/-! The successful redirects are partitioned between clean exceptional blocks and retained blocks. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def funded := if H.exceptionAt d M L a j o then H.cleanKids d M L a S o.parent
  else H.attachedOK d M L a j S o
def successPrice := rs (H.ordList L a) fun q =>
  rs (ascent (H.sourceBook L a) q) (fun o => ind (H.successful d M L a j q S o))*q.p

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

theorem stop_receipt (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (j : Nat) (S : Choice I) (o : Rise I.n) :
    rs (H.ordList L a) (fun q =>
       ind (coveredBy q.top o.child)*ind (H.successful d M L a j q S o)*q.p) =
    ind (H.funded d M L a j S o)*H.stopPrice d M L a j S o := by
  rw [stopPrice,stops,rs_filter,←rs_smul]
  apply rs_congr
  intro q _
  change ind _*ind (H.redirect d M L a j q S o &&
    (H.twin d M L a S o.child q && H.funded d M L a j S o))*q.p = _
  cases H.funded d M L a j S o <;> cases coveredBy q.top o.child <;>
    cases H.redirect d M L a j q S o <;> cases H.twin d M L a S o.child q <;> simp

theorem paid_posts (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (j : Nat) (S : Choice I) :
    H.successPrice d M L a j S =
    rs (H.posts d M L a j S) (fun o => ind (H.funded d M L a j S o)*H.stopPrice d M L a j S o) := by
  unfold successPrice ascent
  simp only [rs_filter,←rs_mul]
  rw [rs_swap,posts,rs_filter]
  apply rs_congr
  intro o _
  rw [stop_receipt]
  by_cases he : H.stops d M L a j S o=[]
  · simp [stopPrice,he]
  have hv : (H.stops d M L a j S o).isEmpty=false :=
    Bool.eq_false_iff.mpr fun hh => he (List.isEmpty_iff.mp hh)
  simp [hv]

theorem paid_split (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (j : Nat) (S : Choice I) :
    H.successPrice d M L a j S =
      rs (H.cleanExceptions d M L a j S) (H.stopPrice d M L a j S) +
      rs (H.keptPosts d M L a j S) (H.stopPrice d M L a j S) := by
  rw [paid_posts,cleanExceptions,exceptionList,keptPosts,rs_filter,rs_filter,rs_filter,←rs_add]
  apply rs_congr
  intro o _
  cases he : H.exceptionAt d M L a j o <;> simp [keepPost,funded,he]
end ConstrainedForest.Instance.TrailSystem
