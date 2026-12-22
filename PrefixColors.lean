import ThreeCutZero
/-! In a clean block the three-cut contradiction applies to the prefix colors of the full tree. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def SamePrefix (q r : Branch I.n) :=
  sameTone (verts H.P) (H.sampleTree d M L a S) H.need (repEdge M S q) (repEdge M S r)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {Q R : Book I.n}

open Sampled
namespace Lit
variable (w : H.Lit d M L a S A Q) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T) (ht : I.Tested s.y (H.inkRows d M))
include w t h hi ht

omit w t h hi ht in
theorem different_symm (hh : ¬H.SamePrefix d M L a S q r) :
    ¬H.SamePrefix d M L a S r q := fun he => hh (FG.sameTone.symm he)

omit ht in
theorem different_part (hc : H.cleanBlock d M L a S A Q=true) (hq : q ∈ Q) (hr : r ∈ Q)
    (hs : sub (wing A (H.splitLabel d M L a S q) b) (wing A (H.splitLabel d M L a S r) c))
    (he : ¬H.SamePrefix d M L a S q r) :
    I.f (diff (wing A (H.splitLabel d M L a S r) c) (wing A (H.splitLabel d M L a S q) b))=true := by
  have hu := (w.line t h).clean_pair t h hi hc hq hr hs
  have hz := mt (fun hh => hu.symm.trans hh) (show ¬H.need (mixCut (H.splitLabel d M L a S q) (H.splitLabel d M L a S r))=false from he)
  have hs' := t.joined.subset_block w.block
  have hv : sub (diff (wing A (H.splitLabel d M L a S r) c)
      (wing A (H.splitLabel d M L a S q) b)) H.P :=
    fun i hh => hs' i (wing_sub _ _ _ _ ((Bool.and_eq_true _ _).mp hh).1)
  change ¬H.need _ = false at hz
  cases hh : I.f H.P with
  | true => simp [need,hh] at hz
  | false =>
    rw [need_fixed hh hv] at hz
    exact Bool.not_eq_false _ |>.mp hz

theorem sorted_contra (hc : H.cleanBlock d M L a S A Q=true) (hq : q ∈ Q) (hr : r ∈ Q)
    (hv : v ∈ Q) {e : Bool}
    (hs : sub (wing A (H.splitLabel d M L a S q) b) (wing A (H.splitLabel d M L a S r) c))
    (hk : sub (wing A (H.splitLabel d M L a S r) c) (wing A (H.splitLabel d M L a S v) e))
    (h1 : ¬H.SamePrefix d M L a S q r) (h2 : ¬H.SamePrefix d M L a S r v)
    (h3 : ¬H.SamePrefix d M L a S q v) : False := by
  have hh := w.three_cut t h hi ht (flank_iff.mpr ⟨q,hq,b,rfl⟩)
    (flank_iff.mpr ⟨r,hr,c,rfl⟩) (flank_iff.mpr ⟨v,hv,e,rfl⟩) hs hk
    (w.different_part t h hi hc hq hr hs h1) (w.different_part t h hi hc hr hv hk h2)
  rw [w.different_part t h hi hc hq hv (sub_trans hs hk) h3] at hh
  contradiction

end Lit
end ConstrainedForest.Instance.TrailSystem
