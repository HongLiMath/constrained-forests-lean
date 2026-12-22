import AttemptSum
/-! A binary step with a large actual increase is either a reattachment or a deviation. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def largeAt := sourceFlag L a o.parent.top && decide (H.augTrace d M L a S q o.child < betaAt j)
  && decide (H.augTrace d M L a S q o.child + etaAt j ≤ H.augTrace d M L a S q o.parent.top)
def redirect := sourceFlag L a o.parent.top && decide (H.augTrace d M L a S q o.child < betaAt j)
  && decide (etaAt j ≤ H.minPort d M o (H.splitLabel d M L a S q))
def veer := H.largeAt d M L a j q S o && decide (H.minPort d M o (H.splitLabel d M L a S q) < etaAt j)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

theorem largeAt_iff : H.largeAt d M L a j q S o=true ↔
    sourceFlag L a o.parent.top=true ∧ H.augTrace d M L a S q o.child < betaAt j ∧
    H.augTrace d M L a S q o.child + etaAt j ≤ H.augTrace d M L a S q o.parent.top := by
  simp [largeAt,and_assoc]

theorem redirect_iff : H.redirect d M L a j q S o=true ↔
    sourceFlag L a o.parent.top=true ∧ H.augTrace d M L a S q o.child < betaAt j ∧
    etaAt j ≤ H.minPort d M o (H.splitLabel d M L a S q) := by
  simp [redirect,and_assoc]

theorem veer_iff : H.veer d M L a j q S o=true ↔
    H.largeAt d M L a j q S o=true ∧ H.minPort d M o (H.splitLabel d M L a S q) < etaAt j := by
  simp [veer]

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s)
include t h
theorem redirect_large (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hr : H.redirect d M L a j q S o=true) : H.largeAt d M L a j q S o=true := by
  obtain ⟨hb,hx,hv⟩ := redirect_iff.mp hr
  exact largeAt_iff.mpr ⟨hb,hx,Rat.le_trans (price_add Rat.le_refl hv) (t.port_incr h hq ho hb)⟩

theorem large_end (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (he : H.largeAt d M L a j q S o=true) :
    betaAt j ≤ H.augTrace d M L a S q o.parent.top :=
  (show ∀ x y a b : Rat, b ≤ a → 0 ≤ x → x+a ≤ y → b ≤ y by intros;grind)
    _ _ _ _ (eta_large j) (t.aug_nn h hq (ascent_iff.mp ho).2.2) (largeAt_iff.mp he).2.2

theorem large_unique (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) (hu : o' ∈ ascent (H.sourceBook L a) q)
    (he : H.largeAt d M L a j q S o=true) (hf : H.largeAt d M L a j q S o'=true) : o=o' := by
  rcases t.joined.ascent_order (ordinary_iff.mp hq).1 ho hu with hd|hs|hs
  · exact hd
  · exact False.elim (Rat.not_lt.mpr (Rat.le_trans (t.large_end h hq ho he) (t.aug_mono h hs))
      (largeAt_iff.mp hf).2.1)
  · exact False.elim (Rat.not_lt.mpr (Rat.le_trans (t.large_end h hq hu hf) (t.aug_mono h hs))
      (largeAt_iff.mp he).2.1)
#print axioms large_unique
end Sampled
end ConstrainedForest.Instance.TrailSystem
