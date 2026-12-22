import SinglePath
/-! Each representative separates the same two nonempty end pieces, also for lists of length one. -/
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

variable (hm : ∃ q, q ∈ Q)
include hm
theorem end_wing (b : Bool) :
    H.pole d M L a S A Q b ∈ H.allWings d M L a S A Q := by
  cases b
  · exact ((w.path t h hi).last (corridor_live hm)).1
  · exact LineSplits.first (corridor_live hm)

theorem end_live (b : Bool) : Live (H.pole d M L a S A Q b) :=
  (w.path t h hi).live _ (w.end_wing t h hi hm b)

theorem end_sub (b : Bool) : sub (H.pole d M L a S A Q b) A :=
  (w.path t h hi).below _ (w.end_wing t h hi hm b)

theorem end_disj : disj (H.pole d M L a S A Q true) (H.pole d M L a S A Q false) :=
  disj_symm ((w.path t h hi).last (corridor_live hm)).2

omit hm in
theorem separates (hq : q ∈ Q) :
    ∃ b, sub (H.pole d M L a S A Q true) (wing A (H.splitLabel d M L a S q) b) ∧
      sub (H.pole d M L a S A Q false) (wing A (H.splitLabel d M L a S q) (!b)) := by
  have he := (w.path t h hi).oriented (corridor_live ⟨q,hq⟩)
    (flank_iff.mpr ⟨q,hq,true,rfl⟩)
  rw [wing_flip] at he
  exact he.elim (fun hh => ⟨true,hh⟩) (fun hh => ⟨false,hh⟩)

theorem common_path :
    ∃ x ∈ verts A, ∃ y ∈ verts A, ∀ q ∈ Q,
      straddles (H.splitLabel d M L a S q) (x,y)=true := by
  obtain ⟨x,hx⟩ := w.end_live t h hi hm true
  obtain ⟨y,hy⟩ := w.end_live t h hi hm false
  refine ⟨x,mem_verts.mpr (w.end_sub t h hi hm true _ hx),
    y,mem_verts.mpr (w.end_sub t h hi hm false _ hy),?_⟩
  intro q hq
  obtain ⟨b,hb,hb'⟩ := w.separates t h hi hq
  simp only [straddles,(wing_iff.mp (hb x hx)).2,(wing_iff.mp (hb' y hy)).2]
  cases b <;> rfl

#print axioms common_path

end Corridor
end ConstrainedForest.Instance.TrailSystem
