import Topside
/-! Choose the side of a serving edge opposite its requested block, using only the orientation of that edge. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

def offPiece (v : Branch I.n) :=
  wing H.P (H.splitLabel d M L a S v) (!(o.child (repEdge M S v).1))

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

theorem request_arm (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o v r) (hx : o.child x=true) :
    H.splitLabel d M L a S v x=o.child (repEdge M S v).1 := by
  have hv := (serving_ord ho hp).1
  have he := straddles_eq.mp (t.serving_cross ho hp)
  have hc : Constant (verts o.child) (H.splitLabel d M L a S v) := by
    apply t.away_constant hv (post_bright (retained_post ho)).block
    intro hs
    exact he ((hs _ (t.rep_nodes hv).1).trans (hs _ (t.rep_nodes hv).2).symm)
  cases hy : o.child (repEdge M S v).1 with
  | true => exact (hc _ (mem_verts.mpr hx) _ (mem_verts.mpr hy)).trans (shore_first t.tree (t.rep_mem hv))
  | false =>
    have hz : o.child (repEdge M S v).2=true := by cases hh : o.child (repEdge M S v).2 <;> grind
    exact (hc _ (mem_verts.mpr hx) _ (mem_verts.mpr hz)).trans (shore_last t.tree (t.rep_mem hv))

theorem off_disjoint (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o v r) : disj o.child (H.offPiece d M L a S o v) := by
  intro x hx
  simp [offPiece,wing,t.request_arm ho hp hx]

theorem off_other (ho : o ∈ H.keptPosts d M L a j S)
    (hp : H.Partners d M L a j o v r) :
    H.offPiece d M L a S o v (repEdge M S r).1=false ∧
    H.offPiece d M L a S o v (repEdge M S r).2=false := by
  have hv := (serving_ord ho hp).1
  have hr := (serving_ord ho (partner_swap hp)).1
  have he := straddles_eq.mp (t.serving_cross ho (partner_swap hp))
  have hc : H.splitLabel d M L a S v (repEdge M S r).1=H.splitLabel d M L a S v (repEdge M S r).2 :=
    (t.tree.fundamental (t.rep_mem hv)).others _ (t.rep_mem hr)
      (fun h' => partner_apart hp (t.rep_inj hv hr h'.symm))
  have hl : H.splitLabel d M L a S v (repEdge M S r).1=o.child (repEdge M S v).1 := by
    cases ht : o.child (repEdge M S r).1 with
    | true => exact t.request_arm ho hp ht
    | false =>
      have hz : o.child (repEdge M S r).2=true := by cases hh : o.child (repEdge M S r).2 <;> grind
      exact hc.trans (t.request_arm ho hp hz)
  simp [offPiece,wing,←hc,hl]

end Sampled
end ConstrainedForest.Instance.TrailSystem
