import AlongPath
/-! The difference between any two nested wings is supported in the tested middle region. -/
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

variable {Q R : Book I.n}

namespace Corridor
variable (w : H.Corridor d M L a S A Q τ) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include w t h hi

theorem pole_mono (hm : ∃ q, q ∈ Q) (hu : U ∈ H.allWings d M L a S A Q)
    (hv : V ∈ H.allWings d M L a S A Q) (hs : sub U V) :
    disj (diff V U) (H.pole d M L a S A Q true) ∧
    disj (diff V U) (H.pole d M L a S A Q false) := by
  have hg := w.path t h hi
  have hp := corridor_live (H:=H) (d:=d) (M:=M) (L:=L) (a:=a) (S:=S) (A:=A) hm
  have h1 (C : I.Cut) (hc : sub C U) : disj (diff V U) C := fun i hh =>
    Bool.eq_false_iff.mpr fun h' => Bool.noConfusion ((diff_disjoint V U i hh).symm.trans (hc i h'))
  have h2 (C : I.Cut) (hc : sub C (diff A V)) : disj (diff V U) C := fun i hh =>
    Bool.eq_false_iff.mpr fun h' => Bool.noConfusion
      ((diff_disjoint A V i (hc i h')).symm.trans ((Bool.and_eq_true _ _).mp hh).1)
  rcases hg.oriented hp hu with ⟨hU,hU'⟩|⟨hU,hU'⟩ <;>
    rcases hg.oriented hp hv with ⟨hV,hV'⟩|⟨hV,hV'⟩
  · exact ⟨h1 _ hU,h2 _ hV'⟩
  · obtain ⟨x,hx⟩ := hg.live _ (LineSplits.first hp)
    exact False.elim (Bool.noConfusion ((diff_disjoint A V x (hV _ hx)).symm.trans (hs x (hU x hx))))
  · obtain ⟨x,hx⟩ := hg.live _ (hg.last hp).1
    exact False.elim (Bool.noConfusion ((diff_disjoint A V x (hV' _ hx)).symm.trans (hs x (hU' x hx))))
  · exact ⟨h2 _ hV,h1 _ hU'⟩

theorem mid_between (hu : U ∈ H.allWings d M L a S A Q)
    (hv : V ∈ H.allWings d M L a S A Q) (hs : sub U V) :
    sub (diff V U) (H.midLane d M L a S A Q) := by
  have hm : ∃ q, q ∈ Q := by
    obtain ⟨q,hq,_⟩ := flank_iff.mp hu
    exact ⟨q,hq⟩
  obtain ⟨h1,h2⟩ := w.pole_mono t h hi hm hu hv hs
  rw [mid_eq hm]
  intro i hi'
  have ha := (w.path t h hi).below V hv i ((Bool.and_eq_true _ _).mp hi').1
  simp [diff,cup,ha,h1 i hi',h2 i hi']

end Corridor
end ConstrainedForest.Instance.TrailSystem
