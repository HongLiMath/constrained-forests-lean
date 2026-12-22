import LevelCharges
/-! At a source the entire history within each of its children is known. Just afterwards the same holds for its top. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def Seen (r : Branch I.n) (after : Bool) (S S' : Choice I) :=
  ∀ v ∈ H.sourceBook L a, srcRank v < srcRank r ∨ (after=true ∧ v=r) → S v=S' v
def Fresh (r : Branch I.n) (after : Bool) (m m' : BlendLaw I) :=
  ∀ v ∈ H.sourceBook L a, srcRank r < srcRank v ∨ (after=false ∧ v=r) → m v=m' v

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

theorem history_child (hr : r ∈ H.sourceBook L a) (ha : A ∈ r.kids)
    (hw : H.Seen L a r false S S') : H.SameBelow L a A S S' := by
  intro v hv hs
  have hl := (t.joined.member _ hr).2.1
  exact hw v hv (.inl (Nat.lt_of_le_of_lt (card_sub hs) (hl.smaller hl.many ha)))

theorem history_top (hr : r ∈ H.sourceBook L a)
    (hw : H.Seen L a r true S S') : H.SameBelow L a r.top S S' := by
  intro v hv hs
  apply hw v hv
  by_cases he : v=r
  · exact .inr ⟨rfl,he⟩
  exact .inl (t.joined.desc_card hv hr he hs)

theorem fresh_child (hr : r ∈ H.sourceBook L a) (ha : A ∈ r.kids)
    (hw : H.Fresh L a r false m m') : ∀ v ∈ H.seniors L a A, m v=m' v := by
  intro v hv
  obtain ⟨ht,hu⟩ := senior_iff.mp hv
  apply hw v ht
  rcases t.late_child hr ha ht hu with he|he
  · exact .inl he
  exact .inr ⟨rfl,he⟩

theorem fresh_top (hr : r ∈ H.sourceBook L a)
    (hw : H.Fresh L a r true m m') : ∀ v ∈ H.seniors L a r.top, m v=m' v := by
  intro v hv
  obtain ⟨ht,hu⟩ := senior_iff.mp hv
  exact hw v ht (.inl (t.late_top hr ht hu))

theorem fresh_record (hr : r ∈ H.sourceBook L a) (hw : H.Fresh L a r true m m') :
    H.recordFee d M L a S r m=H.recordFee d M L a S r m' := by
  unfold recordFee
  split
  · exact visit_eq (t.fresh_top hr hw) _
  exact congrArg (fun x => (1/4096:Rat)*x) (flow_eq (t.fresh_top hr hw) _)

include h in
theorem known_after (t' : H.Sampled d M L a W S') (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q)
    (hw : H.Seen L a o.parent true S S') (j : Nat) :
    H.phaseFee d M L a j q S o true=H.phaseFee d M L a j q S' o true := by
  have hr := (ascent_iff.mp ho).1
  have hu := t.history_top hr hw
  funext m
  simp only [phaseFee,if_true,hu.weight t t' h hq ho j,recordFee,lowFee,
    hu.lowLane t t' h (t.joined.is_block hr)]

end Sampled
end ConstrainedForest.Instance.TrailSystem
