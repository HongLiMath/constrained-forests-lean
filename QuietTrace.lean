import InteriorCharge
/-! Charge the entire rise of the plain trace to long links, even at a strict intermediate block. -/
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

omit t h in
theorem ind_fallback {u v w : Bool} (he : u=true → v≠true → w=true) :
    ind u ≤ ind v+ind w := by
  cases u <;> cases v <;> cases w <;> first | decide +kernel | exact False.elim (Bool.noConfusion (he rfl (by decide)))

theorem quiet_growth (hf : H.TrailBound d) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q)
    (hs : sub B o.parent.top) (hy : H.Quiet d (H.splitLabel d M L a S q) o.child B) :
    H.internalCut d M B (H.splitLabel d M L a S q) ≤
      H.internalCut d M o.child (H.splitLabel d M L a S q) +
      loadOn (H.regionDirect d M true o.parent) (H.splitLabel d M L a S q) := by
  rw [t.direct_sum (ascent_iff.mp ho).1,internalCut,internalCut,←spend_eval,←spend_eval,
    spend,spend,←rs_add]
  apply rs_mono
  intro e he
  rw [←Rat.mul_add]
  exact Rat.mul_le_mul_of_nonneg_left (ind_fallback (t.new_long h hf hq ho hs hy he))
    (rate_nn h.placed h.ready he)

theorem quiet_trace (hf : H.TrailBound d) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q)
    (hs : sub B o.parent.top) (hy : H.Quiet d (H.splitLabel d M L a S q) o.child B) :
    H.plainTrace d M L a S q B ≤ H.plainTrace d M L a S q o.child +
      loadOn (H.regionDirect d M true o.parent) (H.splitLabel d M L a S q) := by
  exact (show ∀ a b c d : Rat, a ≤ b+c → a-d ≤ b-d+c by intros;grind)
    _ _ _ _ (t.quiet_growth h hf hq ho hs hy)

end Sampled
end ConstrainedForest.Instance.TrailSystem
