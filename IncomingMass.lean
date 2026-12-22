import WingCapacity
/-! Monotonicity and packing of incoming capacity. -/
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

theorem arrival_mono (hs : sub U V) : H.arrival d M A U ≤ H.arrival d M A V := by
  unfold arrival evaluate
  apply rs_mono
  intro i hi
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.placed.market_ok h.ready).nn i hi)
  apply ind_mono
  simp only [lands_iff]
  have hx := up_sub hs i.x
  have hy := up_sub hs i.y
  grind

theorem arrival_nn (A U : I.Cut) : 0 ≤ H.arrival d M A U :=
  eval_nonneg (h.placed.market_ok h.ready).nn (fun _ _ => ind_nonneg _)

theorem arrival_two (hu : sub U A) (hv : sub V A) (he : disj U V) :
    H.arrival d M A U+H.arrival d M A V ≤ H.bar d M A := by
  rw [←arrival_cup he,←arrives_all]
  apply h.arrival_mono
  intro i hi
  simp [cup] at hi
  exact hi.elim (hu _) (hv _)

theorem arrival_three (hu : sub U A) (hv : sub V A) (hw : sub Y A)
    (he : disj U V) (hf : disj U Y) (hg : disj V Y) :
    H.arrival d M A U+H.arrival d M A V+H.arrival d M A Y ≤ H.bar d M A := by
  rw [←arrival_cup he]
  refine h.arrival_two ?_ hw ?_
  · intro i hi
    simp [cup] at hi
    exact hi.elim (hu _) (hv _)
  · intro i hi
    simp [cup] at hi
    exact hi.elim (hf _) (hg _)

theorem internal_mono (hs : sub A B) : H.internalCut d M A X ≤ H.internalCut d M B X := by
  unfold internalCut evaluate
  apply rs_mono
  intro i hi
  apply Rat.mul_le_mul_of_nonneg_left _ ((h.placed.market_ok h.ready).nn i hi)
  apply ind_mono
  simp only [hitInside_iff]
  exact fun ⟨hx,hy,hc⟩ => ⟨up_sub hs _ hx,up_sub hs _ hy,hc⟩

end Arena
end ConstrainedForest.Instance.TrailSystem
