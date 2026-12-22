import SubtreeSplit
/-! A coloring drawn by at most three splits restricts to just the descendant splits in each child. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

open FG Sampled Planar
variable {R : Book I.n} {u w₀ : Branch I.n}
namespace Gathered
variable (g : H.Gathered d M L a S v x z R) (t : H.Sampled d M L a W S)
    (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M))
include g t

omit g t in
theorem pair_count (hn : Q.length ≤ 3) : (cutPairs Q).length ≤ Q.length := by
  cases Q with
  | nil => simp [cutPairs]
  | cons _ Q =>
    cases Q with
    | nil => simp [cutPairs]
    | cons _ Q =>
      cases Q with
      | nil => simp [cutPairs]
      | cons _ Q =>
        have hz : Q=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn;omega)
        subst Q
        simp [cutPairs]

theorem kid_low (ha : A ∈ v.kids) (hq : q ∈ inKid R A) : q ∈ H.lowEdges d M L a S A := by
  obtain ⟨hq',hs⟩ := inKid_iff.mp hq
  obtain ⟨B,hb,hl⟩ := g.low _ hq'
  have he := same_child (t.joined.member _ g.regional).2.1 ha hb (t.ord_legal (g.ord _ hq'))
    hs (low_iff.mp hl).2.1
  exact he.symm ▸ hl

theorem kid_drawn (ha : A ∈ v.kids) (hw : H.Drawn d M L a S X v.top R) :
    H.Drawn d M L a S X A (inKid R A) := by
  have hs := (t.joined.member _ g.regional).2.1.below _ ha
  constructor
  · intro q hq
    have hm := inKid_iff.mp hq
    exact ⟨g.ord _ hm.1,hm.2⟩
  intro i u y hu hy he
  obtain ⟨q,hq,hn⟩ := hw.trace i _ _ (hs _ hu) (hs _ hy) he
  refine ⟨q,inKid_iff.mpr ⟨hq,?_⟩,hn⟩
  exact Classical.byContradiction fun hh => hn
    (t.away_constant (g.ord _ hq) (.inr ⟨_,g.regional,ha⟩) hh _ (mem_verts.mpr hu) _ (mem_verts.mpr hy))

include h
theorem kid_paint (ha : A ∈ v.kids) (hw : H.Drawn d M L a S X v.top R)
    (hx : H.Marking d M X) (hn : R.length ≤ 3) :
    H.blockPaint d M L a X A ≤ (2*χ+2*traceLimit)*((inKid R A).length:Rat) := by
  have hm := Nat.le_trans (show (inKid R A).length ≤ R.length from List.length_filter_le _ _) hn
  have hl : ((inKid R A).length:Rat) ≤ 3 := by exact_mod_cast hm
  have hp : ((cutPairs (inKid R A)).length:Rat) ≤ ((inKid R A).length:Rat) := by
    exact_mod_cast pair_count hm
  have hu := rs_mono fun _ hq => (low_iff.mp (g.kid_low t ha hq)).2.2
  rw [rs_const] at hu
  have he := Rat.le_trans hu (Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt trace_pos))
  have ht := le_lt he ((show ∀ t : Rat, 10000*t ≤ 1 → 3*t < 1 by intros;grind) _ trace_tiny)
  have hh := Rat.mul_le_mul_of_nonneg_left hp (Rat.le_of_lt chi_pos)
  exact (show ∀ x a b c t l : Rat, x ≤ 2*c*a+2*b → c*a ≤ c*l → b ≤ l*t →
    x ≤ (2*c+2*t)*l by intros;grind) _ _ _ _ _ _
    (t.drawn_charge h (g.kid_drawn t ha hw) hx ht) hh hu

end Gathered
end ConstrainedForest.Instance.TrailSystem
