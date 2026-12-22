import ThreeCutTest
/-! The internal boundary of a difference of two shores is charged to their two tree edges. -/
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

namespace Arena
variable (h : H.Arena d M s)
include h

omit h in
theorem degree_sub (hs : sub U A) :
    H.bar d M U=H.internalCut d M A U+H.arrival d M A U := by
  have he : wing A U true=U := BSet.ext fun i => by
    rw [wing_iff]
    exact ⟨And.right,fun hh => ⟨hs _ hh,hh⟩⟩
  have hv := H.wing_degree d M A U true
  rwa [he] at hv

omit h in
theorem hit_diff (A X Y : I.Cut) (b c : Bool) (p l : Node I.n) :
    ind (hitInside A (diff (wing A Y c) (wing A X b)) p l) ≤
      ind (hitInside A X p l) + ind (hitInside A Y p l) := by
  by_cases he : hitInside A (diff (wing A Y c) (wing A X b)) p l=true
  · obtain ⟨hx,hy,hn⟩ := hitInside_iff.mp he
    rw [he,ind_true]
    by_cases hv : up X p=up X l
    · have hw : up Y p≠up Y l := by
        intro hh
        apply hn
        cases p with
        | none => contradiction
        | some i =>
          cases l with
          | none => contradiction
          | some j =>
            simp only [up] at hx hy hh hv
            simp [up,diff,wing,hx,hy,hv,hh]
      rw [hitInside_iff.mpr ⟨hx,hy,hw⟩,ind_true]
      exact (show ∀ x : Rat, 0 ≤ x → 1 ≤ x+1 by intros;grind) _ (ind_nonneg _)
    · rw [hitInside_iff.mpr ⟨hx,hy,hv⟩,ind_true]
      exact (show ∀ x : Rat, 0 ≤ x → 1 ≤ 1+x by intros;grind) _ (ind_nonneg _)
  · rw [Bool.eq_false_iff.mpr he,ind_false]
    exact Rat.add_nonneg (ind_nonneg _) (ind_nonneg _)

theorem internal_diff (A X Y : I.Cut) (b c : Bool) :
    H.internalCut d M A (diff (wing A Y c) (wing A X b)) ≤
      H.internalCut d M A X + H.internalCut d M A Y := by
  rw [internalCut,internalCut,internalCut,←eval_add]
  unfold evaluate
  exact rs_mono fun e he => Rat.mul_le_mul_of_nonneg_left
    (hit_diff A X Y b c e.x e.y) ((h.placed.market_ok h.ready).nn _ he)

end Arena
end ConstrainedForest.Instance.TrailSystem
