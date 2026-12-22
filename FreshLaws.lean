import KnownBefore
/-! Every random input used by a newly registered charge is still distributed according to its prior law. -/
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
include t

theorem fresh_kids (hr : r ∈ H.sourceBook L a) (hw : H.Fresh L a r false m m') :
    H.kidFee d M L a S r m = H.kidFee d M L a S r m' :=
  rs_congr fun _ ha => visit_eq (t.fresh_child hr ha hw) _

theorem fresh_attachment (ho : o ∈ rises (H.sourceBook L a))
    (hw : H.Fresh L a o.parent false m m') (hc : H.exceptionAt d M L a j o=false) :
    H.attachFee d M L a j S o m=H.attachFee d M L a j S o m' := by
  obtain ⟨hr,ha⟩ := rises_iff.mp ho
  have he := t.fresh_child hr ha hw
  have hu : ∀ r ∈ H.competitors d M L a j o, m r=m' r := fun _ hh => he _ (competitor_iff.mp hh).1
  rw [attachFee,attachFee,he _ (t.lead_senior ho (regular_iff.mp hc).1),
    visit_eq hu,visit_eq he]

theorem fresh_route (ho : o ∈ rises (H.sourceBook L a))
    (hw : H.Fresh L a o.parent false m m') (j : Nat) (q : Branch I.n) :
    H.routeFee d M L a j q S o m=H.routeFee d M L a j q S o m' := by
  obtain ⟨hr,ha⟩ := rises_iff.mp ho
  unfold routeFee
  split
  · split
    · split
      · exact t.fresh_kids hr hw
      next hc => exact t.fresh_attachment ho hw (Bool.eq_false_iff.mpr hc)
    · rw [zeroFee,zeroFee,bypass,bypass,miss_congr (t.fresh_child hr ha hw)]
  · rfl

theorem fresh_phase (ho : o ∈ rises (H.sourceBook L a))
    (hw : H.Fresh L a o.parent b m m') (j : Nat) (q : Branch I.n) :
    H.phaseFee d M L a j q S o b m=H.phaseFee d M L a j q S o b m' := by
  have hr := (rises_iff.mp ho).1
  cases b
  · have hp := hw _ hr (.inr ⟨rfl,rfl⟩)
    rw [phaseFee,phaseFee,if_neg (by decide),if_neg (by decide),
      deviation_eq (o:=o) hp,t.fresh_route ho hw]
  · rw [phaseFee,phaseFee,if_pos rfl,if_pos rfl,t.fresh_record hr hw]

end Sampled
end ConstrainedForest.Instance.TrailSystem
