import CleanBlock
/-! Local shores and parity cuts with no external entry agree with their global demands. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

theorem clean_top (Q : Book I.n) : H.cleanBlock d M L a S H.P Q=true :=
  emptyPort_root t.tree.support _

theorem no_hit (hq : q ∈ H.ordList L a) (hs : sub q.top A)
    (he : i ∈ H.sampleTree d M L a S) (ho : ¬(A i.1=true ∧ A i.2=true)) :
    straddles (H.splitLabel d M L a S q) i=false :=
  Bool.eq_false_iff.mpr fun hh => ho (by
    rw [(t.tree.shore_cross (t.rep_mem hq) he).mp hh]
    exact ⟨hs _ (t.rep_nodes hq).1,hs _ (t.rep_nodes hq).2⟩)

omit t in
theorem wing_hit (hx : A i.1=true) (hy : A i.2=true) (X : I.Cut) (b : Bool) :
    straddles (wing A X b) i=straddles X i := by
  simp only [straddles,wing,hx,hy]
  cases X i.1 <;> cases X i.2 <;> cases b <;> rfl

theorem lift_cut (hu : emptyPort (H.sampleTree d M L a S) A U=true)
    (he : ∀ i ∈ H.sampleTree d M L a S, A i.1=true → A i.2=true → straddles U i=straddles X i)
    (ho : ∀ i ∈ H.sampleTree d M L a S, ¬(A i.1=true ∧ A i.2=true) → straddles X i=false) :
    H.need U=H.need X := by
  apply H.need_local.agree
  apply t.tree.connected.agree
  intro i hi
  by_cases hA : A i.1=true ∧ A i.2=true
  · exact he i hi hA.1 hA.2
  · obtain ⟨hx,hy⟩ := emptyPort_iff.mp hu i hi hA
    rw [ho i hi hA]
    simp [straddles,hx,hy]

theorem lift_shore (hq : q ∈ H.ordList L a) (hs : sub q.top A)
    (hu : emptyPort (H.sampleTree d M L a S) A (wing A (H.splitLabel d M L a S q) b)=true) :
    H.need (wing A (H.splitLabel d M L a S q) b)=H.need (H.splitLabel d M L a S q) :=
  t.lift_cut hu (fun _ _ hx hy => wing_hit hx hy _ _) (fun _ hi => t.no_hit hq hs hi)

theorem lift_pair (hq : q ∈ H.ordList L a) (hs : sub q.top A)
    (hr : r ∈ H.ordList L a) (ht : sub r.top A)
    (hu : emptyPort (H.sampleTree d M L a S) A
      (mixCut (wing A (H.splitLabel d M L a S q) b) (wing A (H.splitLabel d M L a S r) c))=true) :
    H.need (mixCut (wing A (H.splitLabel d M L a S q) b) (wing A (H.splitLabel d M L a S r) c))=
      H.need (mixCut (H.splitLabel d M L a S q) (H.splitLabel d M L a S r)) := by
  apply t.lift_cut hu
  · intro i _ hx hy
    rw [straddles_mix,straddles_mix,wing_hit hx hy,wing_hit hx hy]
  · intro i hi ho
    rw [straddles_mix,t.no_hit hq hs hi ho,t.no_hit hr ht hi ho]
    rfl

end Sampled
end ConstrainedForest.Instance.TrailSystem
