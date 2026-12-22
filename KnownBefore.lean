import RevealOrder
/-! All coefficients of pre-registration tests are fixed by the history strictly below the parent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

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

theorem known_kids (t' : H.Sampled d M L a W S') (hr : r ∈ H.sourceBook L a)
    (hw : H.Seen L a r false S S') :
    H.kidFee d M L a S r=H.kidFee d M L a S' r := by
  funext m
  apply rs_congr
  intro A ha
  rw [lowFee,lowFee,(t.history_child hr ha hw).lowLane t t' h (.inr ⟨_,hr,ha⟩)]

theorem known_dev (t' : H.Sampled d M L a W S') (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) (hw : H.Seen L a o.parent false S S') (j : Nat) :
    H.devFee d M L a j q S o=H.devFee d M L a j q S' o := by
  obtain ⟨hr,ha,hs⟩ := ascent_iff.mp ho
  have hu := t.history_child hr ha hw
  have hb : IsBlock H.P (H.sourceBook L a) o.child := .inr ⟨_,hr,ha⟩
  have he : H.bargain d M L a q S o=H.bargain d M L a q S' o := by
    rw [bargain,bargain,lighter,lighter,hu.ports t t' hb hq hs false,
      hu.ports t t' hb hq hs true,hu.side t t' hb hq hs]
  rw [devFee,devFee,hu.trace t t' h hb hq hs,hu.smaller t t' hb hq hs,he]

theorem known_route (t' : H.Sampled d M L a W S') (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) (hw : H.Seen L a o.parent false S S') (j : Nat) :
    H.routeFee d M L a j q S o=H.routeFee d M L a j q S' o := by
  obtain ⟨hr,ha,hs⟩ := ascent_iff.mp ho
  have hu := t.history_child hr ha hw
  have hb : IsBlock H.P (H.sourceBook L a) o.child := .inr ⟨_,hr,ha⟩
  have hz : H.zeroWing d M L a q S o=H.zeroWing d M L a q S' o := by
    rw [zeroWing,zeroWing,hu.side t t' hb hq hs false,hu.side t t' hb hq hs]
  unfold routeFee zeroFee attachFee
  simp only [hu.direct t t' h hb hq hs j,hu.twins t t' hb hq hs,
    t.known_kids h t' hr hw,hz,hu.central t t' h hb j]

theorem known_phase (t' : H.Sampled d M L a W S') (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q)
    (hw : H.Seen L a o.parent b S S') (j : Nat) :
    H.phaseFee d M L a j q S o b=H.phaseFee d M L a j q S' o b := by
  cases b
  · funext m
    simp only [phaseFee,Bool.false_eq_true,if_false,t.known_dev h t' hq ho hw j,
      t.known_route h t' hq ho hw j]
  exact t.known_after h t' hq ho hw j

end Sampled
end ConstrainedForest.Instance.TrailSystem
