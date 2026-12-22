import ClippedTotals
/-! The last attempted small landing is paid even if the representative enters it. -/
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

theorem port_step (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hb : sourceFlag L a o.parent.top=true) :
    let X := H.splitLabel d M L a S q
    H.augTrace d M L a S q o.parent.top = H.augTrace d M L a S q o.child +
      H.sourceCut d M o.parent (outWing M S o X) := by
  obtain ⟨hr,ha,hs⟩ := ascent_iff.mp ho
  exact t.binary_step h hq (ordinary_iff.mpr ⟨hr,hb⟩) ha hs rfl

theorem port_incr (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hb : sourceFlag L a o.parent.top=true) :
    H.augTrace d M L a S q o.child + H.minPort d M o (H.splitLabel d M L a S q) ≤
      H.augTrace d M L a S q o.parent.top := by
  rw [t.port_step h hq ho hb]
  exact price_add Rat.le_refl (smaller_port _)

theorem attempt_total (hq : q ∈ H.ordList L a) (j : Nat) :
    rs (ascent (H.sourceBook L a) q) (H.attemptAt d M L a j q S) ≤ betaAt j+etaAt j := by
  have hp := (show ∀ a b : Rat, 0 < a → 0 < b → 0 < a+b by intros;grind) _ _ (beta_pos j) (eta_pos j)
  refine Rat.le_trans ?_ (least_right (H.augTrace d M L a S q H.P) _)
  rw [←t.clip_total h hq hp]
  apply rs_mono
  intro o ho
  have hh := t.asc_mono h ho
  simp only [attemptAt,Bool.and_eq_true,decide_eq_true_iff]
  split
  · rename_i he
    exact attempt_bound hh he.1.2 he.2 (t.port_incr h hq ho he.1.1)
  · exact (show ∀ x y z : Rat, x ≤ y → 0 ≤ least y z-least x z by
      intros;unfold least;split <;> split <;> grind) _ _ _ hh
#print axioms attempt_total

end Sampled
end ConstrainedForest.Instance.TrailSystem
