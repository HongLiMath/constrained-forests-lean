import RequestedWing
/-! Only the requested edge and the two serving representatives can cross a requested wing. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

open Trades
variable {E E' : List (Rise I.n)} {m : Move I} {h₁ h₂ : Link I}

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

theorem request_cross (hq : q ∈ H.stops d M L a j S o) (b : Bool) :
    straddles (H.requestWing d M L a j S o q b) (repEdge M S q)=true := by
  have hm := (stops_iff.mp hq).1
  have hs := (stops_iff.mp hq).2.1
  rw [requestWing,wing_hit (hs _ (t.rep_nodes hm).1) (hs _ (t.rep_nodes hm).2)]
  exact straddles_eq.mpr (t.tree.fundamental (t.rep_mem hm)).crosses

theorem request_boundary (ho : o ∈ H.keptPosts d M L a j S)
    (hq : q ∈ H.stops d M L a j S o) (he : i ∈ H.sampleTree d M L a S)
    (hc : straddles (H.requestWing d M L a j S o q b) i=true) :
    i=repEdge M S q ∨ ∃ r ∈ H.servers d M L a j o, i=repEdge M S r := by
  by_cases hu : o.child i.1=o.child i.2
  · cases h1 : o.child i.1 with
    | false =>
      have h2 := hu.symm.trans h1
      simp [straddles,requestWing,wing,h1,h2] at hc
    | true =>
      rw [requestWing,wing_hit h1 (hu.symm.trans h1)] at hc
      exact .inl ((t.tree.shore_cross (t.rep_mem (stops_iff.mp hq).1) he).mp hc)
  obtain ⟨r,v,hp,h'⟩ := t.serving_only ho he (straddles_eq.mpr hu)
  exact .inr ⟨_,partner_member hp,h'⟩

theorem outer_boundary (hv : v ∈ H.ordList L a) (he : i ∈ H.sampleTree d M L a S)
    (hc : straddles (H.offPiece d M L a S o v) i=true) : i=repEdge M S v := by
  have ht := t.tree.support _ he
  rw [offPiece,wing_hit (mem_verts.mp ht.1) (mem_verts.mp ht.2)] at hc
  exact (t.tree.shore_cross (t.rep_mem hv) he).mp hc

include h hi in
theorem bright_degree (hw : H.Bright d M L a j S A Q) (hu : U ∈ H.allWings d M L a S A Q) :
    H.bar d M U ≤ 11/5 :=
  (show ∀ x b d u : Rat, x ≤ 2+2*b+3*u → b ≤ d → 0<d → 0≤u →
    2+4*d+5*u ≤ 11/5 → x ≤ 11/5 by intros;grind) _ _ _ _ (hw.degree t h hi hu)
      (beta_trace j) trace_pos (up_nn _) Sampled.trace_room

omit t in
include h in
theorem union_degree (hd : disj U V) (hu : H.bar d M U ≤ 11/5) (hv : H.bar d M V ≤ 11/5) :
    H.bar d M (cup U V) ≤ 5 := by
  have hn : 0 ≤ H.shared d M U V :=
    eval_nonneg (h.placed.market_ok h.ready).nn (fun _ _ => ind_nonneg _)
  exact (show ∀ x y z t : Rat, x+y=z+2*t → 0≤t → x≤11/5 → y≤11/5 → z≤5 by intros;grind)
    _ _ _ _ (bar_pair hd) hn hu hv

end Sampled
end ConstrainedForest.Instance.TrailSystem
