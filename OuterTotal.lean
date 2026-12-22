import OuterSide
/-! Separate the cost of the paint inside the block from the global trace of the visible edge. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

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
include t h

omit h in
theorem root_tables (U : I.Cut) :
    H.recordedCut d M L a H.P U=rs (H.sourceBook L a) (H.regCharge d M L a U) := by
  apply rs_congr
  intro r hr
  rw [if_pos (covered_iff.mpr (t.joined.member r hr).1)]

theorem outer_paint (ha : IsBlock H.P (H.sourceBook L a) A) (hs : sub V A)
    (hv : v ∈ H.ordList L a) (hc : straddles A (repEdge M S v)=true)
    (he : U=wing H.P (H.splitLabel d M L a S v) b)
    (hx : H.Marking d M (duo U V)) (ht : H.recordedCut d M L a H.P U < 1) :
    H.paintTotal d M (duo U V) ≤ H.blockPaint d M L a (duo U V) A +
      H.recordedCut d M L a H.P U := by
  rw [←t.prepared.by_ink h,t.root_tables U,blockPaint,branchSum,←rs_add]
  apply rs_mono
  intro r hr
  have hz := t.prepared.table_nonnegative h U r hr
  by_cases hu : sub r.top A
  · rw [if_pos (covered_iff.mpr hu)]
    exact (show ∀ x y : Rat, 0≤y → x≤x+y by intros;grind) _ _ hz
  rw [if_neg (fun h' => hu (covered_iff.mp h')),Rat.zero_add]
  have hw := t.upstream_of_external ha hr hu
  cases hh : sourceFlag L a r.top with
  | true =>
    subst U
    exact Rat.le_trans (t.outer_solid h (ordinary_iff.mpr ⟨hr,hh⟩) hw hv hc hs b) hz
  | false =>
    exact t.prepared.partial_source h hx hr hh ht (hw.narrower hs)

omit t h in
theorem wing_drawn (hq : q ∈ H.ordList L a) (hs : sub q.top A) (b : Bool) :
    H.Drawn d M L a S (duo (wing A (H.splitLabel d M L a S q) b)
      (wing A (H.splitLabel d M L a S q) b)) A [q] := by
  have hc : H.Encoded d M L a S A [q] (wing A (H.splitLabel d M L a S q) b) :=
    flank_code (flank_iff.mpr ⟨q,List.mem_cons_self,b,rfl⟩)
  exact hc.both hc (by simp [hq,hs])

theorem root_trace (hv : v ∈ H.visible d M L a j S) (b : Bool) :
    H.recordedCut d M L a H.P (wing H.P (H.splitLabel d M L a S v) b) < betaAt j := by
  obtain ⟨hr,hs,ht,_⟩ := (t.visible_bright j).valid _ hv
  have hx := t.table_trace h (wing_drawn (S:=S) (A:=H.P) hr hs b) 0
  rw [duo_left,rs_cons,rs_nil,Rat.add_zero] at hx
  exact le_lt hx ht

end Sampled
end ConstrainedForest.Instance.TrailSystem
