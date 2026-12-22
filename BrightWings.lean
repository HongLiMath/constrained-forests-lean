import OuterTotal
/-! Every bright wing has small degree. An exterior color disappears on its block, so the local charge uses only one edge. -/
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

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

open Paint
namespace Bright
variable (w : H.Bright d M L a j S A Q) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M))
include w t h

omit w t h in
theorem inside (hu : U ∈ H.allWings d M L a S A Q) : sub U A :=
  (flank_code hu).1

include hi in
theorem degree (hu : U ∈ H.allWings d M L a S A Q) :
    H.bar d M U ≤ 2+2*betaAt j+3*uPower 90 := by
  obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hu
  obtain ⟨hr,hs,hb⟩ := (w.line t h).light _ hq
  exact (t.wings h hi hr w.block hs b hb).2.2

include hi in
theorem small (hu : U ∈ H.allWings d M L a S A Q) : U ∈ H.smallCuts M := by
  apply h.placed.bar_small h.ready (sub_trans (inside hu) (t.joined.subset_block w.block))
    (need_live (w.lit_side hu))
  exact (show ∀ x b d u : Rat, x ≤ 2+2*b+3*u → b ≤ d → 0<d → 0≤u →
    2+4*d+5*u ≤ 11/5 → x ≤ 11/5 by intros;grind) _ _ _ _ (w.degree t h hi hu)
      (beta_trace j) trace_pos (up_nn _) Sampled.trace_room

omit w in
theorem singleton_draw (hw : H.Drawn d M L a S (duo U V) A [q])
    (hx : H.Marking d M (duo U V)) (hb : H.augTrace d M L a S q A < betaAt j) :
    H.blockPaint d M L a (duo U V) A ≤ 2*betaAt j := by
  have ht : betaAt j < 1 := (show ∀ b : Rat, 4*b≤1 → b<1 by intros;grind) _ (beta_small _)
  have hh := t.drawn_charge h hw hx (by rw [rs_cons,rs_nil,Rat.add_zero]; exact lt_lt hb ht)
  rw [rs_cons,rs_nil,Rat.add_zero,show ((cutPairs [q]).length : Rat)=0 from rfl,
      Rat.mul_zero,Rat.zero_add] at hh
  exact Rat.le_trans hh (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hb) (by decide +kernel))

theorem one_paint (hv : V ∈ H.allWings d M L a S A Q) (hd : disj A U)
    (hx : H.Marking d M (duo U V)) :
    H.blockPaint d M L a (duo U V) A ≤ 2*betaAt j := by
  obtain ⟨q,hq,b,rfl⟩ := flank_iff.mp hv
  obtain ⟨hr,hs,hb,_⟩ := w.valid _ hq
  have hw : H.Drawn d M L a S (duo U (wing A (H.splitLabel d M L a S q) b)) A [q] := by
    refine ⟨by simp [hr,hs],?_⟩
    intro i x y hx hy he
    have hi : i=0 ∨ i=1 := by omega
    rcases hi with rfl|rfl
    · exact False.elim (he ((hd _ hx).trans (hd _ hy).symm))
    · exact ⟨q,List.mem_cons_self,fun hh => he (by simp [wing,hx,hy,hh])⟩
  exact singleton_draw t h hw hx hb

end Bright
end ConstrainedForest.Instance.TrailSystem
